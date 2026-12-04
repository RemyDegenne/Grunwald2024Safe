/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Grunwald2024Safe.GdHK2024.Corollary1
import Grunwald2024Safe.GdHK2024.Corollary2
import Grunwald2024Safe.GdHK2024.Equation22
import Grunwald2024Safe.GdHK2024.Equation29
import Grunwald2024Safe.GdHK2024.Equation32
import Grunwald2024Safe.GdHK2024.Equation6
import Grunwald2024Safe.GdHK2024.Equation9
import Grunwald2024Safe.GdHK2024.Example1
import Grunwald2024Safe.GdHK2024.Example2
import Grunwald2024Safe.GdHK2024.Example3
import Grunwald2024Safe.GdHK2024.Example4
import Grunwald2024Safe.GdHK2024.Proposition1
import Grunwald2024Safe.GdHK2024.Proposition2
import Grunwald2024Safe.GdHK2024.Proposition3
import Grunwald2024Safe.GdHK2024.SafeTTest
import Grunwald2024Safe.GdHK2024.Theorem1
import Grunwald2024Safe.GdHK2024.Theorem1Full
import Grunwald2024Safe.GdHK2024.Theorem1Grow
import Grunwald2024Safe.GdHK2024.Theorem1Regrow
import Grunwald2024Safe.GdHK2024.Theorem2

/-! # Comparator solution module

The solution side of the [comparator](https://github.com/leanprover/comparator) setup in
`comparator/`: this module imports the project files proving the headline results listed in
`formalization.yaml`, so its environment contains, at the exact names stated (with `sorry`) in
the `comparator/Challenge_*.lean` files, the headline theorems of the paper (see
`comparator/README.md`). -/
