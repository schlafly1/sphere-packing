/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The certificate tree for the pure-checker theorems (N6Pure/CheckC.lean, N6Pure/CheckLean.lean;
see N6Pure/README.md). Not a default target.

This reads certs/local25w.hex (gitignored, 78 MB; fetch it with scripts/fetch_local25w.sh) like
N6/Local/Cert.lean does, but it does not import N6/Local/Cert.lean: that module also runs the C checker
(`cert_ok`, `checkGridWT`), which the pure choices should neither run nor depend on. `hex_sha_pure`
re-checks the file's sha256 (not needed for soundness: the theorems hold for whatever tree is there).
-/
import RealFPGridX.Sha256

namespace N6.LocalW.Pure

open RealFP.Grid

/-- The certificate file, as in N6/Local/Cert.lean (with its trailing newline). -/
def hexFile : String := include_str "../certs/local25w.hex"

/-- The tree: the file without the trailing newline (78,304,247 hex digits). -/
def hexL : String := (hexFile.splitOn "\n").headD ""

theorem hex_sha_pure :
    Sha256.hex hexFile.toUTF8 = "1bd88fa23785fe9a17302c1a961930f5a0616cc4b27ed5cd4f13e839993ee88c" := by
  native_decide

end N6.LocalW.Pure
