# lgt-su3: snapshot of a fork of mrdouglasny/lgt

This folder is a snapshot of branch `su3-port` of a fork of
<https://github.com/mrdouglasny/lgt> (Apache-2.0, see `LICENSE`) at commit
`296561f`. The upstream history is not included. The fork adds the SU(n) port,
general local actions and the gauge-Higgs and heavy-quark results; the files it
changed carry "SU(n) port and general-action version 2026 dsteele3141" or their
own copyright line. Commit hashes cited in the paper's Supplementary Materials
refer to this list.

Upstream base and the fork's commits (oldest first):

```
BASE b8793cc 2026-07-21 Use canonical Apache-2.0 LICENSE text for GitHub/Reservoir license detection
03589ba  2026-11-13  Port strong-coupling mass gap to SU(n); SU(3) d=4 corollary
de752e6  2026-11-13  Sharpen strong-coupling window: exact Dobrushin condition, 6(d-1)+1 neighbours
5d8b3d2  2026-11-13  SU(3) trace range: Re Tr >= -3/2 widens window to log(19/18)/9
c2351d0  2026-11-13  tanh single-site TV bound: SU(3) window to log(10/9)/9 (~1/85)
bd4a1e7  2026-11-13  Odds-ratio single-site TV bound: SU(3) window to 2log(10/9)/9 (~1/43)
f804d60  2026-11-13  Averaged single-link bound: SU(3) d=4 mass gap for beta < 1/19
050cee7  2026-11-13  README and docstrings: SU(n) port and the SU(3) window history
27ebadb  2026-11-13  General-weight Gibbs specification (GenGibbs)
a6fc4ba  2026-11-13  General local actions: Dobrushin influence bound and covariance decay
53c91fb  2026-11-13  Explicit mass from a blocked Dobrushin window
5d9b2b0  2026-11-13  Single-link terms leave the Dobrushin window unchanged (gauge-Higgs in unitary gauge)
da9e78c  2026-11-13  Unitary gauge for the gauge-Higgs model: Haar bi-invariance on SU(n), gauge-invariant integrals, Higgs integral drops out, hopping = single-link terms
296561f  2026-11-13  Heavy quarks: gamma matrices, plaquette spin trace -8, kappa^4 term = Wilson shift, mass gap at beta + 16 nf kappa^4 < 1/19
```
