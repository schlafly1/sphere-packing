# N6Pure: the local certificate through the pure-Lean checker (two choices)

`local_L25` (N6/Statement.lean) is proved with `cert_L`, whose certificate check `cert_ok` runs realfp's C
grid checker `checkGridWT` (c/grid_w.c) under `native_decide`. That stays as it is. This folder adds a second
route to the same statement in which the certificate is checked by realfp's pure-Lean checker
`checkGridWPureF`, whose soundness is proved in Lean (`proveWPure_valid`, standard axioms only), with the
tapes checked by the proved validator (`tapes_valid` in N6/Local/PureValid.lean). You choose which interval
arithmetic that Lean checker runs on:

| choice | library | interval operations | how to build | full-tree estimate |
|---|---|---|---|---|
| (3) | `N6PureC` | realfp's C kernels (normal build) | `lake build N6PureC` | 4.5 h on spark2; about 11 h on the 8-vCPU box |
| (2) | `N6PureLean` | pure Lean, no C kernels | `IV64_BACKEND=pure lake build N6PureLean`, in its own checkout | not run; very roughly 10x choice (3), i.e. days |

Both give the same Lean statements, under different names:

* `N6.LocalW.Pure.cert_ok_pureC` / `cert_ok_pureLean`: `checkGridWPureF DLV 0 hexL ((boxes bsL).map toIC) = true`, by `native_decide`;
* `N6.LocalW.Pure.cert_L_pureC` / `cert_L_pureLean`: `WHolds PL [] ys` on the box `bsL` (`cert_L_pure` with its hypothesis discharged);
* `N6.local_L25_pureC` / `N6.local_L25_pureLean`: the statement of `local_L25`, via `local_L25_of_cert`.

None of these libraries is a default target and nothing in `N6` imports them, so `lake build` and the
approved statements are unchanged. The certificate format is unchanged.

## How the choice is made

The backend is a build setting of realfp's core library, not something a Lean file can pick:
`IV64_BACKEND=pure` (an environment variable, because Lake does not pass `-K` options to required packages)
makes realfp's `@[iv64_by]` operations use their Lean definitions instead of the C kernels. The compiled
code that `native_decide` runs is then pure Lean (realfp's grid libraries are still precompiled, so it is
compiled Lean, not interpreted). Without it (or with `IV64_BACKEND=c`) the same Lean checker calls the C
kernels (AVX-512 or RN+error term, as the machine allows).

Each of `CheckC.lean` and `CheckLean.lean` starts with a check of `Interval64.Directed.backendId` and stops the
build with a message if the backend is not the one the file is for, before the long `native_decide`. It also
prints the backend name in the build log. So `cert_ok_pureLean` can only be built by a pure-backend build and
`cert_ok_pureC` only by a C build.

Switching `IV64_BACKEND` changes the flags of realfp's core, so Lake rebuilds realfp, `N6/Local` and their
dependents (`N6.Local.FromCert` and its imports, including their own `native_decide` checks, then run with the
pure backend). Use a separate checkout (or copy of `lean-n6` with its `.lake/packages`) for the pure build so
the normal build is not rebuilt back and forth. On the box this took about 10 minutes up to `N6Pure.Smoke`
(Mathlib is not rebuilt).

## Smoke test (no certificate file needed)

`lake build N6PureSmoke` (or `IV64_BACKEND=pure lake build N6PureSmoke`) runs the same path on one small
subtree of certs/local25w.hex (depth 9, 582 bits) and its sub-box `bsSub`, and proves
`N6.LocalW.PureSmoke.sub_holds : InBoxes ys bsSub → WHolds PL [] ys` from `sub_check` by `native_decide`.
Measured on the box (2026-12-16, 8-vCPU Xeon with AVX-512; times include about 7–9 s of `WData.build`):
`sub_check` 9.5 s with the C kernels, 27.3 s with the pure backend.

## The full run (not started)

1. Fetch the tree: `scripts/fetch_local25w.sh` (puts certs/local25w.hex in place, sha256 1bd88fa2…e88c).
2. Choice (3): `lake build N6PureC`. Choice (2): in a separate checkout, `IV64_BACKEND=pure lake build N6PureLean`.
   Use a watchdog on memory and expect hours (3) or days (2); the one long step is the `native_decide` of
   `cert_ok_pureC` / `cert_ok_pureLean` (the build log shows its interpretation time).
3. Audit: the file prints `#print axioms N6.local_L25_pureC` (or `_pureLean`).

## What is trusted

The Lean kernel; `proveWPure_valid` and `local_L25_of_cert` (proved); and `Lean.ofReduceBool` for each
`native_decide`, that is, the Lean compiler and the compiled code: `tapes_valid` (validator),
`cert_ok_pure*` (the checker), and the native_decide checks that `local_L25_of_cert` already depends on in
N6.Local.FromCert (the same ones as `local_L25`, except `cert_ok`). In choice (3) the compiled code includes
realfp's C interval kernels; in choice (2) it does not. Neither choice uses the C grid checkers
(`checkGridWT`, c/grid_w.c). `N6Pure/Cert.lean` also checks the file's sha256 (`hex_sha_pure`), which
soundness does not need.

## The main theorems through the pure checkers (global and local)

The global campaign behind `a5` (N6/Global/Campaign.lean: realfp `n6_campaign_box0`, the C checkers) can also go
through realfp's pure-Lean format-5 checker: realfp `RealFPGridN6NDFullPure.n6_campaign_box0_pure` (branch
`wip-purecheck-vx`), over the gitignored modules that `grid/n6/gen_tabcert.py --pure`, `gen_finecert.py --pure` and
`gen_ndfull.py --pure` generate in realfp. Same statement shape, with the table `tab_d2_pure` (same witness atoms and
header as `tab_d2`, by `rfl`).

| library | file | what | backend |
|---|---|---|---|
| `N6PureMainOfCerts` | `N6Pure/MainOfCerts.lean` | `N6.n6_main_of_certs`, `N6.n6_nonempty_iff_of_certs`, `N6.n6_angle_of_certs` from `h_a5 : A5Stmt` and `h_local : LocalStmt`; `N6.FinalP.a5_of_campaign` | any (no certificate) |
| `N6PureMainC` | `N6Pure/MainC.lean` | `N6.n6_main_pureC`, `N6.n6_nonempty_iff_pureC`, `N6.n6_angle_pureC` (choice 3) | C kernels (stops if `backendId = 2`) |
| `N6PureMainLean` | `N6Pure/MainLean.lean` | `N6.n6_main_pureLean`, `N6.n6_nonempty_iff_pureLean`, `N6.n6_angle_pureLean` (choice 2) | pure Lean (stops unless `backendId = 2`) |

`A5Stmt` is the statement of `N6.Global.a5_ct` and `LocalStmt` that of `N6.local_L25`. Because
N6/Final/Nest.lean imports N6.Global.Campaign (hence the C full-global modules), `N6Pure/Final/{Nest,D3,Euler,Main}.lean`
are copies of N6/Final/ in namespace `N6.FinalP`, importing N6.Global.C6 instead; in the copy of Main, `star_congr`
and `star_empty` take `h_a5` and `h_local` in place of `a5_ct` and `LocalW.cert_L`. N6/ is unchanged, and none of
these libraries is a default target or imported by N6.

`N6PureMainC` / `N6PureMainLean` need the realfp `--pure` generated modules and certs/local25w.hex, and run every
pure global and local check under `native_decide`. **Full pure global builds have not been run.** Sizing (realfp,
2026-12-16, 8-vCPU box): one bulk root (B028 root 0) takes 127 s with the pure checker `XP.ND.ndRange` (C interval
kernels, choice 3) against 2.6 s with the C checker, about 49×; choice (2) is slower again. What was checked:
`lake build N6PureMainOfCerts N6PureSmoke` (`LEAN_NUM_THREADS=2`), and `MainC` / `MainLean` type-checked against
temporary `sorry` stubs for the generated modules and for `local_L25_pureC` / `_pureLean` (removed afterwards; in the
C build `MainLean`'s only error was its backend guard).

`#print axioms` for the `_of_certs` theorems: `propext`, `Classical.choice`, `Quot.sound` and the `native_decide`
axioms of the geometric checks they share with N6/Statement.lean (Center, Exist, Final.contact_ok, Flex, Tab.ObA); no
`sorryAx`.

The realfp pin in lakefile.lean / lake-manifest.json is `wip-purecheck-vx` (which renames realfp's core package
`interval64` to `realfp_core`; the manifest entry is renamed to match).
