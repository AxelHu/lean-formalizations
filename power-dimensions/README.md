# Hausdorff dimensions of Cartesian powers

[Lean 4.29.0 statements and verification](formal/README.md) · [Repeated positions](formal/PDJoint.lean) · [Allocation](formal/PDGroups.lean) · [Exact table checks](profiles.py)

The formal proofs cover the general metric inequalities for repeated samples and the finite allocation for support dimensions. The realization theorem, estimates on Fourier decay and additional orbit results are proved on paper. See the linked scope for individual hypotheses and dependencies.

Run the following commands in this directory. Use Python 3.10 or later with assertions enabled. For Lean, the argument is a Lake project whose external packages have the nine revisions pinned in verify.py. The script checks them before building the local modules from source.

~~~sh
sha256sum -c SHA256SUMS
python3 -B profiles.py
python3 -B formal/verify.py /path/to/pinned/project
~~~

The table check has no external dependencies. At order seven it compares the proposed loss 9/2 with the exact minimum 35/8. The corrected upper dimension is 7 − 35/8 = 21/8. Both the original and the corrected tables are printed. The exact linear programs use all the partitions specified in the paper.

The companion code is released under the MIT license of this repository. External dependencies retain their own licenses.
