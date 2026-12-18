# Read one successful development report, then the optional baseline and tables.
BEGIN { FS = OFS = "\t" }

function fail(reason) {
    print "dev-import: " reason > "/dev/stderr"
    error = 1
    exit 2
}

# A new slot number does not change the name of the assumption.
function roots(caller, text, edges, names,   count, fields, i, name) {
    if (text == "none") return
    count = split(text, fields, ", ")
    for (i = 1; i <= count; i++) {
        name = fields[i]
        if (!sub(/@[0-9]+$/, "", name)) fail("invalid assumption " name)
        edges[caller, name] = 1
        names[name] = 1
    }
}

FILENAME == "-" {
    if ($1 == "DEV" && $2 ~ /^(translated|checked|reused)$/) {
        present[$3] = 1
        roots($3, $4, current, now)
    }
    if ($1 == "SUMMARY") {
        for (i = 2; i <= NF; i++) {
            if ($i ~ /^module=/) module = substr($i, 8)
            if ($i ~ /^mode=/) mode = substr($i, 6)
        }
    }
    next
}

FILENAME == ARGV[2] {
    if (sub(/^LOCAL ASSUMPTIONS /, "")) {
        split($0, row, ": ")
        roots(row[1], row[2], previous, old)
        verified[row[1]] = 1
        reported++
    }
    if (/^[0-9]+ checked, 0 failed, [0-9]+ outside the subset$/) {
        checked = $0 + 0
        complete++
    }
    next
}

# The table can include more than one profile of a module.
FNR == 1 {
    if ($2 != "module" || $3 != "profile" || $4 != "consumer") fail("invalid table " FILENAME)
    root = ($5 == "root" ? 5 : $6 == "root" ? 6 : 0)
    if (!root) fail("missing root column in " FILENAME)
    tables[FILENAME] = 1
    next
}
{
    if (!$root || !$2 || !$3 || !$4) fail("incomplete row in " FILENAME)
    all[FILENAME, $2, $root] = 1
    if ($2 == module && $3 == profile) {
        if (!(($4, $root) in previous)) fail("baseline differs from " FILENAME)
        replaced[FILENAME, $4, $root] = 1
    } else rest[FILENAME, $2, $root] = 1
}

END {
    if (error) exit 2
    if (!module || !mode) fail("missing module or mode")
    if (ARGC > 2 && (complete != 1 || reported != checked)) fail("incomplete --show-assumptions log")
    for (table in tables) {
        for (key in previous)
            if (!((table SUBSEP key) in replaced)) fail("baseline differs from " table)
        for (name in now) rest[table, module, name] = 1
    }
    for (key in all) { split(key, pair, SUBSEP); before[pair[1]]++ }
    for (key in rest) { split(key, pair, SUBSEP); after[pair[1]]++ }
    if (ARGC > 2) {
        for (caller in verified) if (!(caller in present)) {
            print "UNAVAILABLE", caller
            unavailable++
        }
        for (key in previous) if (!(key in current)) {
            split(key, pair, SUBSEP)
            print "REMOVED", pair[1], pair[2]
        }
        for (key in current) if (!(key in previous)) {
            split(key, pair, SUBSEP)
            print "ADDED", pair[1], pair[2]
        }
    }
    print "DEV-ROOTS", mode, module, profile, (ARGC > 2 ? "baseline=" length(old) : "-"), "current=" length(now), "unavailable=" unavailable+0
    for (table in tables) print "DEV-OVERLAY", mode, table, "baseline=" before[table]+0, "current=" after[table]+0, "unavailable=" unavailable+0
}
