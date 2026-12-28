import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `ReplayPacketAtom`

One declaration of `Hilbert16.Blueprint.Elimination.FiniteFormulas`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- An actual positive packet function in a full independent coordinate chart.
The coordinate equivalence retains every slot; its ordinary and free arguments
are not replaced by a lower-dimensional graph before taking ambient jets.
At the `q`-th anchor the packet is read at the formula inputs together with
the fixed parameters `parameter q` of that anchor (the original free inputs
held fixed in the square inverse problem); these parameters are not formula
inputs, and ambient jets are taken in the formula inputs only.
Source: `05-elimination.tex:96–98,261–282,307–312,497–499`. -/
structure ReplayPacketAtom (D : ℕ) where
  Tag : Type
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  ordinaryPoint : Space ordinaryCount
  core : PacketCore Tag signature ordinaryCount ordinaryPoint
  data : PacketData core
  path_supply : PacketPathSupply core data
  positive : core.tree.array.IsPositive
  parameterCount : ℕ
  parameter : ℕ → Space parameterCount
  coordinates : Space (D + parameterCount) ≃L[ℝ] Space (ordinaryCount + freeCount)
  domain : ℕ → Set (Space D)
  domain_open : ∀ q, IsOpen (domain q)
  value : ℕ → Space D → ℝ
  analytic : ∀ q, AnalyticOnNhd ℝ (value q) (domain q)
  admissible : ∀ q x, x ∈ domain q → coordinates (Fin.append x (parameter q)) ∈ core.realDomain
  actual_value : ∀ q x hx,
    (core.realCentral (coordinates (Fin.append x (parameter q))) (admissible q x hx)).value =
      (value q x : ℂ)
