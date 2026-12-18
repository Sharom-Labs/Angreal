lake := env_var_or_default("HOME", "") + "/.elan/bin/lake"

build:
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} build

test-verin: build
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} env lean Tests/Verin.lean

test: test-verin
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} build AngrealExamples
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} env lean Tests/Polynomial.lean
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} env lean Tests/Failures.lean
    env LEAN_NUM_THREADS=1 nice -n 10 {{lake}} env python3 Tests/cache.py
    nice -n 10 python3 -I Tests/sage_oracle.py
