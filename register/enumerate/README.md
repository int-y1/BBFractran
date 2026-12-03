# Register machine enumerators

## Build instructions

Currently, only Windows is supported. Sorry, Linux users.

These commands will build and run the program.

```
./ac rm
./ac rm20261108
./ac rm20261113
./ac rm20261114
./ac rm20261201
```

The program will produce output here:

* stderr will show information to help with debugging the enumerator.
* The file `tmp.txt` contains the output of the enumeration. This file is intended to be studied further or shared.
* The files `tmp_sz*_step.txt` (or `tmp_sz*_reg.txt`) contain the top champions for each size.

## Explanation of `rm`

TODO: fill this in later.

## Explanation of `rm20261108`

* Get the top 100 champions.
* Warning: `EXPAND_HOLDOUT` can cause the same holdout to appear twice.

## Explanation of `rm20261113`

* Add a PDLM decider.
* Improve champion tiebreaking.
* Warning: `EXPAND_HOLDOUT` can cause the same holdout to appear twice.

## Explanation of `rm20261114`

* Add multithreading.
* Warning: `EXPAND_HOLDOUT` can cause the same holdout to appear twice.

## Explanation of `rm20261201`

* Simulate 20000000 steps to detect halting.
* Remove `USE_RESULTS` (it's not that useful).
* Warning: `EXPAND_HOLDOUT` can cause the same holdout to appear twice.

TODO: Try to implement `EXPAND_HOLDOUT` so that the same holdout doesn't appear twice.
