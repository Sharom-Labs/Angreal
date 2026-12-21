lake := env_var_or_default("HOME", "") + "/.elan/bin/lake"

build:
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} build

test-verin: build
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} env lean Tests/Verin.lean

# The resident checker (checker/): its own Lake package, Lean core only.
build-checker:
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} -d checker build

test-checker: build-checker
    nice -n 10 python3 -I checker/Tests/resident.py checker/.lake/build/bin/angreal-check

test: test-verin test-checker
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} build AngrealExamples
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} env lean Tests/Polynomial.lean
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} env lean Tests/Failures.lean
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} env python3 Tests/cache.py
    nice -n 10 python3 -I Tests/sage_oracle.py
