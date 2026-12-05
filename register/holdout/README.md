# Holdouts lists

Each holdouts list is stored in a file called `sz(x)_(y).txt`, where `(x)` is the program size and `(y)` is the number of holdouts.

## Errata / File changes

(none so far)

## Size 6

* `sz6_44.txt` (Nov 8, 2026): Direct output from `rm20261108` using `USE_RESULTS=nullopt`.
* No holdouts (Nov 8, 2026): After applying the "Power Difference Limit Mod" decider. Only `GRAPH_PDLM(3)` was used.

MBB(6) = 49.

## Size 7

* `sz7_9831.txt` (Nov 8, 2026): Direct output from `rm20261108` using `USE_RESULTS={{6,49}}`.
* No holdouts (Nov 8, 2026): After applying the "Power Difference Limit Mod" decider. Only `GRAPH_PDLM(3)` was used.

MBB(7) = 231.

## Size 8

* `sz8_2940547.zip` (Nov 10, 2026): Direct output from `rm20261108` using `USE_RESULTS={{7,231}}`.
  * Warning: There are 1947546 distinct machines. The duplicates are caused by how `rm20261108` implemented `EXPAND_HOLDOUT`.
* `sz8_11140.txt` (Nov 11, 2026): After applying the "Power Difference Limit Mod" decider. Only `GRAPH_PDLM(3)` and `GRAPH_PDLM(4)` were used. PDLM with higher limits didn't work.
* `sz8_404.txt` (Nov 12, 2026): After applying the "1D Progress Certificates" decider. All 10736 certificates were verified in Lean 4.36.0-rc1.
* `sz8_6.txt` (Nov 12, 2026): After applying the "N-Dimensional Progress Certificates" decider with a time budget of 300s. No machines exceeded the time budget. All 398 NDPC certificates were verified in Lean 4.36.0-rc1.

## Size 9

* `sz9_6953075.zip` (Nov 15, 2026): Direct output from `rm20261114` using `USE_RESULTS={{7,231}}` (~641 core-hours). Uncompressed size is 291421044 bytes. For reference, `rm20261114` produced `sz8_11140.txt` in ~8.54 core-hours.
  * Warning: There are 5682887 distinct machines. The duplicates are caused by how `rm20261114` implemented `EXPAND_HOLDOUT`.
* `sz9_247899.zip` (Nov 20, 2026): After applying the "1D Progress Certificates" decider with `boot_rfl=True`. Uncompressed size is 10374471 bytes. The 6705176 1DPC certificates took ~208 core-hours to generate, and ~6550 core-hours to verify in Lean 4.36.0-rc1. Lean used 1.92 GiB of RAM on the worst certificate (`0+B_1-IC_1+D_2-AE_3+F_0-CG_1-HD_2+A_3-G*`).
* `sz9_18768.txt` (Nov 21, 2026): After applying the "N-Dimensional Progress Certificates" decider with `boot_rfl=True` and a time budget of 3600s. 103 machines exceeded the time budget. The 229131 NDPC certificates took ~116 core-hours to generate, and ~265 core-hours to verify in Lean 4.36.0-rc1. Lean used 4.95 GiB of RAM on the worst certificate (`0-IB_1+C_2+D_3-AE_2-FB_3+G_1-HE_0+F_3-C*`).

## MBB(10,2)

* `sz10x2_8647.txt` (Dec 1, 2026): Direct output from `rm20261114` using a modified `expand_tnf` and `USE_RESULTS={{7,231}}` (~132 core-hours).
  * Warning: There are 6875 distinct machines. The duplicates are caused by how `rm20261114` implemented `EXPAND_HOLDOUT`.
* `sz10x2_3354.txt` (Dec 1, 2026): After applying the "Power Limit Mod" decider. Only `GRAPH_PLM(9)` and `GRAPH_PLM(12)` were used.
* No holdouts (Dec 1, 2026): After simulating all 3354 machines to halt. The champion `0+B_0+C_0+D_1-JE_1+F_1+G_0-HJ_0-I*_0-ED_0+A` took 13146374 steps to halt.

MBB(10,2) = 13146374.

## MBB(11,2)

* `sz11x2_67004.zip` (Dec 4, 2026): Direct output from `rm20261201` using a modified `expand_tnf` (~3190 core-hours). Uncompressed size is 3405643 bytes. For reference, `rm20261201` fully enumerated and solved MBB(10,2) in ~135 core-hours.
  * Warning: There are 23410 distinct machines. The duplicates are caused by how `rm20261201` implemented `EXPAND_HOLDOUT`.
* `sz11x2_23410.txt` (Dec 4, 2026): After removing duplicates.
