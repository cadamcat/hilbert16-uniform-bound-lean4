import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TailTerms
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ConstantProductControl
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedCoefficients
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSeries
/-! # Finite operands of the retained series at one exponent -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.OwningSymbols
open Hilbert16.RetestCompatibility.DerivativePassive

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

theorem CoefficientTerms.retained (C : PacketCore T F n b) (D : PacketData C) (p : Fin m)
    (π : Space p.val) (c : ℂ) : CoefficientTerms (retainedConstCoef C D p π c) := by
  exact CoefficientTerms.const C D p π c

/-- Each exponent has a finite list, including exponents outside
the support. There is no uniform cutoff across the exponents.
Source: `04-calculus.tex:245–268,315–354,356–390`. -/
def SeriesTerms (s : TailSeries C D i hi) : Prop :=
  ∀ a, CoefficientTerms (s.coef a)

namespace SeriesTerms

variable {s t : TailSeries C D i hi}

theorem zero (C : PacketCore T F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m) :
    SeriesTerms (TailSeries.zero C D i hi) :=
  fun _ => CoefficientTerms.zero C D _ _

theorem add (hs : SeriesTerms s) (ht : SeriesTerms t) : SeriesTerms (s.add t) :=
  fun a => (hs a).add (ht a)

theorem listSum (xs : List (TailSeries C D i hi)) (terms : ∀ u ∈ xs, SeriesTerms u) :
    SeriesTerms (TailSeries.listSum C D i hi xs) := by
  induction xs with
  | nil => exact zero C D i hi
  | cons u xs ih =>
    exact (terms u (List.mem_cons_self ..)).add (ih fun v hv => terms v (List.mem_cons_of_mem u hv))

theorem later {y : CoefTail C D ⟨i.val + 1,hi⟩ 0} (hy : CoefficientTerms y) :
    SeriesTerms (TailSeries.later (i := i) (hi := hi) y) := by
  intro a
  simp only [TailSeries.later]
  split
  · exact hy.cast _
  · exact CoefficientTerms.zero _ _ _ _

theorem constant (C : PacketCore T F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (c : ℂ) : SeriesTerms (RetainedSeries.constant C D i hi c) :=
  later (i := i) (hi := hi) (CoefficientTerms.retained C D _ _ c)

theorem posPart (hs : SeriesTerms s) : SeriesTerms s.posPart := by
  intro a
  simp only [TailSeries.posPart]
  split
  · exact CoefficientTerms.zero _ _ _ _
  · exact hs a

/-- Each pair of support exponents is formed with the estimates of
the corresponding coefficient product. Source: 04-calculus.tex:245–313,407–429. -/
theorem mul (hs : SeriesTerms s) (ht : SeriesTerms t) (control : s.ProductControl t) :
    SeriesTerms (s.mul t control) := by
  intro a
  simp only [TailSeries.mul]
  apply CoefficientTerms.sum
  intro u hu
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hu
  have pair := (Set.Finite.mem_toFinset (TailSeries.pairs_finite s t a)).mp (Finset.mem_toList.mp q.2)
  exact ((hs q.1.1).mul (ht q.1.2) _ _ (control _ pair.1 _ pair.2.1)).cast _

theorem scale (hs : SeriesTerms s) (c : ℂ) : SeriesTerms (RetainedSeries.scale c s) := by
  intro a
  simp only [RetainedSeries.scale]
  split
  · exact ((CoefficientTerms.retained C D ⟨i.val + 1,hi⟩ 0 c).mul (hs a) _ _
      (IndependentDerivatives.constantProductControl 0 c (s.coef a).tail)).cast _
  · exact CoefficientTerms.zero _ _ _ _

theorem euler (hs : SeriesTerms s) : SeriesTerms (RetainedSeries.euler s) := by
  intro a
  simp only [RetainedSeries.euler]
  split
  · exact ((CoefficientTerms.retained C D ⟨i.val + 1,hi⟩ 0 (a : ℂ)).mul (hs a) _ _
      (IndependentDerivatives.constantProductControl 0 (a : ℂ) (s.coef a).tail)).cast _
  · exact CoefficientTerms.zero _ _ _ _

/-- Read the terms of a finite power through its own product steps.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
theorem pow (hs : SeriesTerms s) (r : ℕ) (control : s.PowerControl r) :
    SeriesTerms (RetainedSeries.pow s r control) := by
  induction r with
  | zero => exact constant C D i hi 1
  | succ r ih => exact (ih control.1).mul hs (control.2 control.1)

theorem locSum (v : ℕ → TailSeries C D i hi) (δ : ℝ) (hδ : 0 < δ)
    (hv : ∀ r, ∀ a ∈ (v r).support, r * δ ≤ a) (terms : ∀ r, SeriesTerms (v r)) :
    SeriesTerms (TailSeries.locSum v δ hδ hv) := by
  intro a
  simp only [TailSeries.locSum]
  apply CoefficientTerms.sum
  intro u hu
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
  exact terms r a

/-- At each exponent use the finitely many powers in its support sum.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
theorem geom (hs : SeriesTerms s) (pos : s.Positive) (control : ∀ n, s.PowerControl n) :
    SeriesTerms (RetainedSeries.geom s pos control) := by
  unfold RetainedSeries.geom
  exact locSum _ _ _ _ (fun n => hs.pow n (control n))

/-- At each exponent use the finitely many powers in its support sum.
Source: 04-calculus.tex:245–313,356–385,407–429. -/
theorem exp (hs : SeriesTerms s) (pos : s.Positive) (control : ∀ n, s.PowerControl n) :
    SeriesTerms (RetainedSeries.exp s pos control) := by
  unfold RetainedSeries.exp
  apply locSum
  exact fun r => (hs.pow r (control r)).scale _

#print axioms geom
#print axioms exp
#print axioms euler

end SeriesTerms
end Hilbert16.CleanRoom.Calculation
