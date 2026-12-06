/-
Copyright 2026 Chi-Hsien Hsieh.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Oqp35Ame.Ame13_26Official

/-!
# Palomar Solution: Existence of an `AME(13, 26)` Pure State (OQP #35)

Discharges `OpenQuantumProblem35.pandya_ame13_26_exists : OpenQuantumProblem35.ExistsAME 13 26`
from the pure-kernel Hilbert-space formalization in `Oqp35Ame.Ame13_26Official`.
-/

@[expose] public section

namespace OpenQuantumProblem35

/-- Pure-kernel proof that an `AME(13, 26)` state exists, formalizing Pandya's mixed-phase
construction (`arXiv:2612.00509`, Sec. IV.4). -/
theorem pandya_ame13_26_exists : ExistsAME 13 26 :=
  Oqp35Ame.Ame13_26Official.pandya_ame13_26_exists

end OpenQuantumProblem35
