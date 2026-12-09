#!/bin/sh
# Runs each tests/*.mu and compares its output against the .mu.expect file
# next to it. With --update, rewrites the .mu.expect files instead; review
# the changes with `git diff tests/`.
#
# usage: scripts/test.sh [--update] [tests/foo.mu ...]
# The interpreter is $MU, or ./mu by default.
#
# Each test runs with its memory and time limited, so one that never ends,
# allocating as it goes, fails rather than taking the machine down with it:
# $MU_TEST_MEMORY kilobytes of virtual memory, a gigabyte by default, and
# $MU_TEST_SECONDS seconds, ten by default.

mu=${MU:-./mu}
memory=${MU_TEST_MEMORY:-1000000}
seconds=${MU_TEST_SECONDS:-10}
update=
if [ "$1" = --update ]; then
  update=1
  shift
fi
[ $# -eq 0 ] && set -- tests/*.mu

failed=0
for test in "$@"; do
  actual=$(ulimit -v "$memory"; timeout "$seconds" "$mu" "$test" 2>&1)
  case $? in 124) actual="$actual
(stopped after $seconds seconds)";; esac
  if [ -n "$update" ]; then
    printf '%s\n' "$actual" > "$test.expect"
  elif ! printf '%s\n' "$actual" | diff -u --label "$test.expect" --label actual "$test.expect" -; then
    failed=$((failed + 1))
  fi
done

[ -n "$update" ] && exit 0
echo "$(($# - failed)) of $# tests passed"
[ "$failed" -eq 0 ]
