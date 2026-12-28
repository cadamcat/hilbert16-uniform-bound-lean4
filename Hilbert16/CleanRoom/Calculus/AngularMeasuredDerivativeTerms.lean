import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredProductSource
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedProductTerm
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
/-! # The common measured rate in a finite derivative source sum

All terms of a finite source sum retain the same measured lower rate.
The term count and the prefactor may increase with the derivative word.
Source: 03-separation.tex:174–205; 04-calculus.tex:245–268,356–402,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {V : PacketAtlas Tag F n b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {L : ∀ i, TailEvalOn R V (E i)} {B : DifferentiatedPacketBounds A E}

def MeasuredDerivativeTerms (B : DifferentiatedPacketBounds A E) (i : ι) (s : Bool)
    (j : Fin m) (H : RateThreshold m) (prec bound reserve rate : ℝ) (track : ℝ → Prop)
    (D : Set ℂ) (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ count : ℕ, ∃ term : Fin count → {p : ProductContribution B i s j H prec bound reserve track //
      rate ≤ reserve * (p.source.precision * p.source.costLower) ∧ productRetainsReserve p},
    count ≤ N ∧ (j.val = 0 → count = 0) ∧
      ∀ z ∈ D, f z = ∑ q, (term q).val.source.value z

namespace MeasuredDerivativeTerms

variable {i : ι} {s : Bool} {j : Fin m} {H : RateThreshold m}
  {prec bound reserve rate : ℝ} {track : ℝ → Prop} {D : Set ℂ} {N N' : ℕ} {f g : ℂ → ℂ}

/-- The empty list contributes zero, 04-calculus.tex:356–402. -/
theorem zero (hf : ∀ z ∈ D, f z = 0) :
    MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N f := by
  refine ⟨0, Fin.elim0, Nat.zero_le _, fun _ => rfl, ?_⟩
  intro z hz
  rw [hf z hz]
  simp

/-- A local defect identity transfers the same list, 04-calculus.tex:356–402. -/
theorem congr (h : MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N f)
    (he : ∀ z ∈ D, g z = f z) :
    MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N g := by
  obtain ⟨c, t, hc, hr, ht⟩ := h
  exact ⟨c, t, hc, hr, fun z hz => (he z hz).trans (ht z hz)⟩

/-- An upper bound on the number of summands suffices, 04-calculus.tex:356–402. -/
theorem mono (h : MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N f)
    (hle : N ≤ N') : MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N' f := by
  obtain ⟨c, t, hc, hr, ht⟩ := h
  exact ⟨c, t, hc.trans hle, hr, ht⟩

/-- Combine the two sides of the Leibniz rule, 04-calculus.tex:356–402. -/
theorem add (h : MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N f)
    (h' : MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N' g) :
    MeasuredDerivativeTerms B i s j H prec bound reserve rate track D (N + N') (fun z => f z + g z) := by
  obtain ⟨c, t, hc, hr, ht⟩ := h
  obtain ⟨d, v, hd, hr', hv⟩ := h'
  let e := (Fintype.equivFin (Fin c ⊕ Fin d)).symm
  refine ⟨_, fun k => Sum.elim t v (e k), ?_, ?_, ?_⟩
  · simpa using Nat.add_le_add hc hd
  · intro hj
    simp [hr hj, hr' hj]
  intro z hz
  refine Eq.trans ?_ (Fintype.sum_equiv e _
    (fun q => (Sum.elim t v q).val.source.value z) (fun _ => rfl)).symm
  change f z + g z = _
  rw [Fintype.sum_sum_type, ht z hz, hv z hz] <;> rfl

/-- Enumerate the fibers of a finite sum. Each fiber has the same upper
bound, 04-calculus.tex:245–268,356–402. -/
theorem sum {J : Type} [Fintype J] (v : J → ℂ → ℂ)
    (h : ∀ q, MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N (v q)) :
    MeasuredDerivativeTerms B i s j H prec bound reserve rate track D (Fintype.card J * N)
      (fun z => ∑ q, v q z) := by
  classical
  unfold MeasuredDerivativeTerms at h
  choose c t spec using h
  let I := Σ q, Fin (c q)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let get (q : I) := t q.1 q.2
  refine ⟨_, fun k => get (e k), ?_, ?_, ?_⟩
  · unfold I
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _q : J, N := Finset.sum_le_sum fun q _ => by simpa using (spec q).1
      _ = _ := by simp
  · intro hj
    unfold I
    rw [Fintype.card_sigma]
    exact Finset.sum_eq_zero fun q _ => by simp [(spec q).2.1 hj]
  intro z hz
  refine Eq.trans ?_ (Fintype.sum_equiv e _ (fun x => (get x).val.source.value z) (fun _ => rfl)).symm
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun q _ => (spec q).2.2 z hz

/-- Word splits and the bands below a label are finite lists. Repeated
entries retain their multiplicities, 04-calculus.tex:356–402. -/
theorem list {J : Type} (l : List J) (v : J → ℂ → ℂ)
    (h : ∀ q ∈ l, MeasuredDerivativeTerms B i s j H prec bound reserve rate track D N (v q)) :
    MeasuredDerivativeTerms B i s j H prec bound reserve rate track D (l.length * N)
      (fun z => (l.map (fun q => v q z)).sum) := by
  induction l with
  | nil => exact zero fun _ _ => rfl
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ((h a List.mem_cons_self).add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))).congr
      fun _ _ => by simp

/-- Apply the retained product calculation to each term of the input
defect on the indicated region. The multiplier can also be the constant one
for the direct slot term, 04-calculus.tex:356–402,407–429. -/
theorem multiplied (X : TailLabelBoundsOn R V A E B L)
    {α : Space j.val} (ha : R.RequestedMainLabel s ⟨j.castSucc, α⟩)
    (w : List (ComplexDerivativeSlot (n+k))) (hw : w ∈ R.derivatives)
    (dir : DefectDirection (n+k))
    (hD : D ⊆ ((A.test i).onTail R (L i).room).mainRegion R X.threshold s j α)
    (mult : ℂ → ℂ) {keep K r : ℝ}
    (hhalf : (1 / 2 : ℝ) ≤ keep) (hkeep : keep ≤ 1) (reserveKeep : B.joinReserve ≤ keep)
    (hp : prec ≤ keep * X.sourcePrecision)
    (hb : X.constant * Real.exp K ≤ bound)
    (loss : ∀ q, SourceMultiplierBound
      (sourceOnUse D ((X.sources i s j α ha w hw dir).source q)) mult keep K)
    (ready : ∀ u, H.Ready (A.test i).path u → X.threshold.Ready (A.test i).path u)
    (tracked : ∀ θ, track θ → TailSourceFactorOutput B X θ)
    (hr : r ≤ reserve * keep)
    (hjoin : ∀ θ, TailSourceFactorOutput B X θ → SelectedJoinReserve X r)
    (measured : ∀ q : Fin (X.sources i s j α ha w hw dir).count,
      let src := (X.sources i s j α ha w hw dir).source q
      rate ≤ r * (src.precision * src.costLower)) :
    MeasuredDerivativeTerms B i s j H prec bound reserve rate track D X.sourceCount
      (fun z => mult z * liftedDefect ((L i).raw s ⟨j.castSucc, α⟩) w dir z) := by
  let U := X.sources i s j α ha w hw dir
  have item := fun q : Fin U.count => exists_measured_product_contribution X
    (ha := ha) (hw := hw) (dir := dir) q D hD mult hhalf hkeep reserveKeep hp hb
    (loss q) ready tracked hr hjoin (measured q)
  choose t ht using item
  refine ⟨U.count, fun q => ⟨t q, (ht q).1, (ht q).2.1⟩, X.source_count .., U.root_count, ?_⟩
  intro z hz
  change mult z * liftedDefect ((L i).raw s ⟨j.castSucc, α⟩) w dir z = _
  rw [U.exact_sum z (hD hz), Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => ((ht q).2.2 z hz).symm

end MeasuredDerivativeTerms

#print axioms MeasuredDerivativeTerms.list
#print axioms MeasuredDerivativeTerms.multiplied

end Hilbert16.CleanRoom
