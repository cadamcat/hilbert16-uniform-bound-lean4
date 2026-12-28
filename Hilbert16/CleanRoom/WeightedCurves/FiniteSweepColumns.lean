import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.WeightedCurves.CarriedSweepColumns
/-! # Simultaneous good windows for a finite list of sweeps

The union has a good column in each ready interval of the admitted
family. The same point and its short entering windows are good for
each of the original sweeps.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Join the sweep lattices of finitely many members. -/
def GoodSweeps.finiteUnion : {v : ℕ} → (Fin v → GoodSweeps C) → GoodSweeps C
  | 0, _ => GoodSweeps.empty C
  | _ + 1, S => (S 0).append (finiteUnion fun i => S i.succ)

/-- A box in every member's neighbourhood is a box of the union. -/
theorem GoodSweeps.finiteUnion_fits (S : Fin v → GoodSweeps C) {box : Set (ComplexSpace n)}
    (fit : ∀ e, box ⊆ (S e).sweeps.near) : box ⊆ (finiteUnion S).sweeps.near := by
  induction v with
  | zero => exact subset_univ _
  | succ v ih =>
    exact subset_inter (fit 0) (ih (fun e => S e.succ) (fun e => fit e.succ))

/-- The order bound of all members bounds the order of the union. -/
theorem GoodSweeps.finiteUnion_order (S : Fin v → GoodSweeps C) {order : ℕ}
    (bounds : ∀ e, (S e).sweeps.order ≤ order) : (finiteUnion S).sweeps.order ≤ order := by
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih => exact max_le (bounds 0) (ih (fun e => S e.succ) (fun e => bounds e.succ))

/-- Safety in the union implies safety for each member's lattices and
owner bands at the very same inputs. -/
theorem GoodSweeps.finiteUnion_sets (S : Fin v → GoodSweeps C) (δ : ℝ) (j : Option (Fin m)) (e : Fin v) :
    (finiteUnion S).sets δ j ⊆ (S e).sets δ j := by
  induction v with
  | zero => exact e.elim0
  | succ v ih =>
    rw [finiteUnion, sets_append]
    refine Fin.cases inter_subset_left (fun i => inter_subset_right.trans (ih (fun e => S e.succ) i)) e

/-- On one admitted family, the sweeps of the fitted finite list have
a common good column and its common native windows. The box and orders
are the original controls, and the threshold uses their rate and gap
expressions.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,223–241`. -/
theorem ServedChart.sweptColumns_finUnion (V : ServedChart C) (A : ControlledPacketTests F b R ι)
    (carried : V.carrier.Carries A) (S : Fin v → GoodSweeps V.chart)
    (fit : ∀ e, closure R.ordinary.larger ⊆ (S e).sweeps.near)
    (jets : ∀ e, (S e).sweeps.order ≤ R.jetOrder)
    (taylor : ∀ e, (S e).sweeps.order ≤ R.taylorOrder) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, δ ≤ δ₀ →
      ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i a, (A.test i).geometry.commonStart < a →
        (∀ u ∈ Icc a (a + R.safeIntervalLength), H.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + R.safeIntervalLength), ∀ e,
          GoodWindows (A.test i) R.collarWindowConstant
            (Icc (u - R.safeIntervalLength / 3) (u + R.safeIntervalLength / 3))
            (packetRealSourcePath (A.test i)) ((S e).sets δ) u := by
  obtain ⟨δ₀, positive, sweep⟩ := V.sweptColumns A carried (GoodSweeps.finiteUnion S)
    (GoodSweeps.finiteUnion_fits S fit) (GoodSweeps.finiteUnion_order S jets)
    (GoodSweeps.finiteUnion_order S taylor)
  refine ⟨δ₀, positive, fun δ small => ?_⟩
  obtain ⟨H, numerical, columns⟩ := sweep δ small
  refine ⟨H, numerical, fun i a start ready => ?_⟩
  obtain ⟨u, wherePaid, good⟩ := columns i a start ready
  exact ⟨u, wherePaid, fun e => ⟨GoodSweeps.finiteUnion_sets S δ none e good.column,
    fun j hj active t time close => GoodSweeps.finiteUnion_sets S δ (some j) e
      (good.window j hj active t time close)⟩⟩

#print axioms GoodSweeps.finiteUnion_sets
#print axioms ServedChart.sweptColumns_finUnion

end Hilbert16.CleanRoom
