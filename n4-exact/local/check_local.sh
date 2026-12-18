#!/bin/sh
# Re-verify the local (shell) certificate: rho_in = 0.0212 <= rho_cert = 10663/500000 (rigorous center bound), rho_out = 0.15.
cd "$(dirname "$0")/.."
./local/n4shell_check n4_cand.txt local/shell_015.cert
