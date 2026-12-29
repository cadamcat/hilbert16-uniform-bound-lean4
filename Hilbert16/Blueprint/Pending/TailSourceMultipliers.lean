import Hilbert16.Blueprint.Pending.RetainedSourceProduct
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
/-! # Losses of factors multiplying actual tail defects

The local cutoff evaluation travels with each source term. Addition
concatenates terms. In the product rule, only the factors multiplying
each nonzero term enter its loss estimate.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
  {H H₁ H₂ : RateThreshold m}

/-- The finite budget needed to multiply a particular source and retain λ.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
def SourceMultiplierBound (s : PacketSource E sign j H) (factor : ℂ → ℂ)
    (keep K : ℝ) : Prop :=
  ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → s.value z ≠ 0 →
    logPlusNorm (factor z) ≤ (1 - keep) * s.precision * s.cost z + K

/-- The selected join cost is a lower comparison for this term.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem multiplier_join_scale (s : PacketSource E sign j H) {p : Fin m} {z : ℂ}
    (hjoin : s.mechanism.joinIndex = some p)
    (hz : z ∈ (T.geometry.room sign j).domain) (hr : H.Ready T.path z.re)
    (hv : s.value z ≠ 0) : s.costLower * T.path.joinCost p z.re ≤ s.cost z := by
  have h := s.cost_comparison z hz hr hv
  cases hm : s.mechanism with
  | cutoff => simp [hm, SourceMechanism.joinIndex] at hjoin
  | join q hq =>
    have he : q = p := by simpa [hm, SourceMechanism.joinIndex] using hjoin
    simpa [hm, SourceMechanism.baseline, he] using h

/-- Domain and readiness changes preserve a selected source's mechanism and cost.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
def sourceAtThreshold (src : PacketSource E sign j H₁)
    (hr : ∀ t, H.Ready T.path t → H₁.Ready T.path t) : PacketSource E sign j H where
  mechanism := src.mechanism
  value := src.value
  support := src.support
  cost := src.cost
  costLower := src.costLower
  costLower_positive := src.costLower_positive
  cost_comparison := fun z hz hh => src.cost_comparison z hz (hr z.re hh)
  cost_positive := fun z hz hh => src.cost_positive z hz (hr z.re hh)
  prefactor := src.prefactor
  prefactor_positive := src.prefactor_positive
  precision := src.precision
  precision_positive := src.precision_positive
  estimate := fun z hz hh => src.estimate z hz (hr z.re hh)

/-- A local choice of representative for the cutoff of a source term.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
abbrev LocalTailCutoff (_E : PacketEvaluation C T) :=
  ∀ c : C.Cutoff, Σ D : Set ℂ, LiftedEvaluation (C.cutoff c) D T.input

/-- A source term with the cutoff evaluation on which its support was proved.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
abbrev LocalTailSource (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (H : RateThreshold m) :=
  Σ cutoff : LocalTailCutoff E,
    PacketSource { E with cutoffDomain := fun c => (cutoff c).1,
                          cutoff := fun c => (cutoff c).2 } sign j H

/-- Select a pair of local cutoff and term before projecting either field.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–415. -/
def localSourcePair {a b : ℕ} (f : Fin a → LocalTailSource E sign j H)
    (g : Fin b → LocalTailSource E sign j H) : Fin (a+b) → LocalTailSource E sign j H :=
  Fin.addCases f g

/-- The left summand keeps its own cutoff.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–415. -/
theorem localSourcePair_left {a b : ℕ} (f : Fin a → LocalTailSource E sign j H)
    (g : Fin b → LocalTailSource E sign j H) (q : Fin a) :
    localSourcePair f g (Fin.castAdd b q) = f q :=
  Fin.addCases_left q

/-- The right summand keeps its own cutoff.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–415. -/
theorem localSourcePair_right {a b : ℕ} (f : Fin a → LocalTailSource E sign j H)
    (g : Fin b → LocalTailSource E sign j H) (q : Fin b) :
    localSourcePair f g (Fin.natAdd a q) = g q :=
  Fin.addCases_right q

/-- Concatenate the two lists on the common admitted part of the sum domain.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
def sumTailSourcesOfUses {S S₁ S₂ : PacketRequest m n k b}
    {V V₁ V₂ : PacketAtlas Tag F n b} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    (L : TailEvalOn S V E) {L₁ : TailEvalOn S₁ V₁ E} {L₂ : TailEvalOn S₂ V₂ E}
    (D₁ : TailSourcesOn L₁ sign j α word direction H₁)
    (D₂ : TailSourcesOn L₂ sign j α word direction H₂)
    (h₁ : (T.onTail S L.room).mainRegion S H sign j α ⊆
      (T.onTail S₁ L₁.room).mainRegion S₁ H₁ sign j α)
    (h₂ : (T.onTail S L.room).mainRegion S H sign j α ⊆
      (T.onTail S₂ L₂.room).mainRegion S₂ H₂ sign j α)
    (r₁ : ∀ t, H.Ready T.path t → H₁.Ready T.path t)
    (r₂ : ∀ t, H.Ready T.path t → H₂.Ready T.path t)
    (hdom : (T.onTail S L.room).mainRegion S H sign j α ⊆ L.domain sign ⟨j.castSucc, α⟩)
    (hadd : Set.EqOn (liftedDefect (L.raw sign ⟨j.castSucc, α⟩) word direction)
      (fun z => liftedDefect (L₁.raw sign ⟨j.castSucc, α⟩) word direction z +
        liftedDefect (L₂.raw sign ⟨j.castSucc, α⟩) word direction z)
      ((T.onTail S L.room).mainRegion S H sign j α)) :
    TailSourcesOn L sign j α word direction H := by
  let src : Fin (D₁.count + D₂.count) → LocalTailSource E sign j H :=
    localSourcePair (E := E) (sign := sign) (j := j) (H := H) (fun q => ⟨D₁.cutoff q, sourceAtThreshold (D₁.source q) r₁⟩)
      (fun q => ⟨D₂.cutoff q, sourceAtThreshold (D₂.source q) r₂⟩)
  refine { count := D₁.count + D₂.count
           cutoff := fun q => (src q).1
           source := fun q => (src q).2
           domain := hdom
           exact_sum := ?_
           root_count := fun h => by rw [D₁.root_count h, D₂.root_count h] }
  intro z hz
  rw [hadd hz]
  dsimp only
  rw [D₁.exact_sum z (h₁ hz), D₂.exact_sum z (h₂ hz), Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro q _
    have h : src (Fin.castAdd D₂.count q) = ⟨D₁.cutoff q, sourceAtThreshold (D₁.source q) r₁⟩ :=
      localSourcePair_left _ _ q
    exact (congrArg (fun a : LocalTailSource E sign j H => a.2.value z) h).symm
  · apply Finset.sum_congr rfl
    intro q _
    have h : src (Fin.natAdd D₁.count q) = ⟨D₂.cutoff q, sourceAtThreshold (D₂.source q) r₂⟩ :=
      localSourcePair_right _ _ q
    exact (congrArg (fun a : LocalTailSource E sign j H => a.2.value z) h).symm

/-- A source term contributes only on the region of its actual use.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
def sourceOnUse (D : Set ℂ) (s : PacketSource E sign j H) : PacketSource E sign j H := by
  classical
  have active {z : ℂ} (h : D.indicator s.value z ≠ 0) : s.value z ≠ 0 := by
    intro hz
    exact h (by simp [Set.indicator, hz])
  exact { s with
    value := D.indicator s.value
    support := fun _ h => s.support (active h)
    cost_comparison := fun z hz hh hv => s.cost_comparison z hz hh (active hv)
    cost_positive := fun z hz hh hv => s.cost_positive z hz hh (active hv)
    estimate := fun z hz hh => by
      by_cases h : z ∈ D
      · simpa only [Set.indicator_of_mem h] using s.estimate z hz hh
      · simp only [Set.indicator_of_notMem h, norm_zero]
        exact (mul_pos s.prefactor_positive (Real.exp_pos _)).le }

/-- Restriction to the used region leaves the contribution there unchanged.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem sourceOnUse_value (D : Set ℂ) (s : PacketSource E sign j H) {z : ℂ}
    (hz : z ∈ D) : (sourceOnUse D s).value z = s.value z := by
  change D.indicator s.value z = s.value z
  exact Set.indicator_of_mem hz _

/-- An active restricted source is an active original source on the used region.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem sourceOnUse_active (D : Set ℂ) (s : PacketSource E sign j H) {z : ℂ}
    (h : (sourceOnUse D s).value z ≠ 0) : z ∈ D ∧ s.value z ≠ 0 := by
  have hz : z ∈ D := by
    by_contra hn
    exact h (Set.indicator_of_notMem hn _)
  exact ⟨hz, fun hv => h ((sourceOnUse_value D s hz).trans hv)⟩

/-- The applicable comparison is the cutoff cost or the earlier join cost.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
def sourceLossScale (s : PacketSource E sign j H) (z : ℂ) : ℝ :=
  match s.mechanism.joinIndex with
  | none => s.cost z
  | some p => T.path.joinCost p z.re

/-- One common fraction of the comparison scale is below the cost on active points.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem sourceLossScale_le (s : PacketSource E sign j H) {l₀ : ℝ}
    (hlpos : 0 ≤ l₀) (hl₀ : l₀ ≤ 1) (hl : l₀ ≤ s.costLower) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hr : H.Ready T.path z.re)
    (hv : s.value z ≠ 0) : l₀ * sourceLossScale s z ≤ s.cost z := by
  have hc := s.cost_positive z hz hr hv
  unfold sourceLossScale
  split
  · exact mul_le_of_le_one_left hc.le hl₀
  · rename_i p hp
    by_cases hJ : 0 ≤ T.path.joinCost p z.re
    · exact (mul_le_mul_of_nonneg_right hl hJ).trans (multiplier_join_scale s hp hz hr hv)
    · exact (mul_nonpos_of_nonneg_of_nonpos hlpos (le_of_not_ge hJ)).trans hc.le

end Hilbert16.Blueprint
