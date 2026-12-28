import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IdentityBoundsTransport
import Hilbert16.Blueprint.Pending.RetainedSourceProduct
import Hilbert16.Blueprint.Systems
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

/-- A loss estimate for the actual multiplier of each term of one request.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
def SourceMultiplierLossEvent {ι : Type} (A : ControlledPacketTests F b R ι)
    {σ : ι → Type} (active : ∀ i, σ i → Set ℂ)
    (lossScale currentLoss : ∀ i, σ i → ℂ → ℝ)
    (factor : ∀ i, σ i → ℂ → ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → EventuallyInFamilyThreshold A (fun K G =>
    0 ≤ K ∧ ∀ i q z, z ∈ active i q → G.Ready (A.test i).path z.re →
      logPlusNorm (factor i q z) ≤ currentLoss i q z + η * lossScale i q z + K)

/-- The finite budget needed to multiply a particular source and retain λ.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
def SourceMultiplierBound (s : PacketSource E sign j H) (factor : ℂ → ℂ)
    (keep K : ℝ) : Prop :=
  ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → s.value z ≠ 0 →
    logPlusNorm (factor z) ≤ (1 - keep) * s.precision * s.cost z + K

/-- The current loss and the remaining loss fit the precision spent at this term.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem multiplier_bound_of_budgets {keep ρ p₀ l₀ p U S L K : ℝ} {a : ℂ}
    (hmargin : 0 ≤ 1 - keep - ρ) (hp₀ : 0 ≤ p₀) (hprecision : p₀ ≤ p) (hU : 0 ≤ U)
    (hscale : l₀ * S ≤ U) (hcurrent : L ≤ ρ * p * U)
    (hlog : logPlusNorm a ≤ L + ((1 - keep - ρ) * p₀ * l₀) * S + K) :
    logPlusNorm a ≤ (1 - keep) * p * U + K := by
  have hs := mul_le_mul_of_nonneg_left hscale (mul_nonneg hmargin hp₀)
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprecision hmargin) hU
  nlinarith only [hlog, hs, hp, hcurrent]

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

/-- At one finite request the source list of a finite fold consists of the concatenated sources.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem finite_sum_exact {D : Set ℂ} {s : ℕ} (count : Fin s → ℕ)
    (src : ∀ a, Fin (count a) → LocalTailSource E sign j H)
    (defect : Fin s → ℂ → ℂ)
    (hdefect : ∀ a z, z ∈ D → defect a z = ∑ q, (src a q).2.value z)
    (z : ℂ) (hz : z ∈ D) :
    (∑ a, defect a z) = ∑ aq : Σ a, Fin (count a), (src aq.1 aq.2).2.value z := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => hdefect a z hz

/-- The selected source list of a finite fold, including the empty fold.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
def finiteFoldSources {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {α : Space j.val} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} (L : TailEvalOn S V E)
    {s : ℕ} (count : Fin s → ℕ)
    (src : ∀ a, Fin (count a) → LocalTailSource E sign j H)
    (defect : Fin s → ℂ → ℂ)
    (hroot : j.val = 0 → ∀ a, count a = 0)
    (hdom : (T.onTail S L.room).mainRegion S H sign j α ⊆ L.domain sign ⟨j.castSucc, α⟩)
    (hparts : ∀ a z, z ∈ (T.onTail S L.room).mainRegion S H sign j α →
      defect a z = ∑ q, (src a q).2.value z)
    (hsum : Set.EqOn (liftedDefect (L.raw sign ⟨j.castSucc, α⟩) word direction)
      (fun z => ∑ a, defect a z) ((T.onTail S L.room).mainRegion S H sign j α)) :
    TailSourcesOn L sign j α word direction H := by
  let I := Σ a : Fin s, Fin (count a)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let term (q : Fin (Fintype.card I)) : LocalTailSource E sign j H :=
    src (e.symm q).1 (e.symm q).2
  refine { count := Fintype.card I
           cutoff := fun q => (term q).1
           source := fun q => (term q).2
           domain := hdom
           exact_sum := ?_
           root_count := ?_ }
  · intro z hz
    rw [hsum hz]
    dsimp only
    exact (finite_sum_exact count src defect hparts z hz).trans
      (Fintype.sum_equiv e (fun aq => (src aq.1 aq.2).2.value z)
        (fun q => (term q).2.value z) (fun aq =>
          (congrArg (fun aq : I => (src aq.1 aq.2).2.value z) (e.symm_apply_apply aq)).symm))
  · intro hj
    have himpossible (a : I) : False := by
      exact Nat.not_lt_zero _ (a.2.isLt.trans_le (hroot hj a.1).le)
    exact Fintype.card_eq_zero_iff.mpr ⟨himpossible⟩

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

/-- One Leibniz step after evaluation and word selection.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem product_step {E₁ E₂ : PacketEvaluation C T} (D : Set ℂ)
    (left : PacketSource E₁ sign j H) (right : PacketSource E₂ sign j H)
    (l r out : ℂ → ℂ) (keep K : ℝ) (hk : 0 < keep) (hk₁ : keep ≤ 1)
    (hl : SourceMultiplierBound (sourceOnUse D left) r keep K)
    (hr : SourceMultiplierBound (sourceOnUse D right) l keep K)
    (hdefect : Set.EqOn out (fun z => r z * left.value z + l z * right.value z) D) :
    ∃ (a : PacketSource E₁ sign j H) (b : PacketSource E₂ sign j H),
      a.mechanism = left.mechanism ∧ b.mechanism = right.mechanism ∧
      a.cost = left.cost ∧ b.cost = right.cost ∧
      a.precision = keep * left.precision ∧ b.precision = keep * right.precision ∧
      Set.EqOn out (fun z => a.value z + b.value z) D := by
  obtain ⟨a, haM, haV, haC, _, haP, _⟩ := (sourceOnUse D left).retainedProduct r keep hk hk₁ K hl
  obtain ⟨b, hbM, hbV, hbC, _, hbP, _⟩ := (sourceOnUse D right).retainedProduct l keep hk hk₁ K hr
  exact ⟨a, b, haM, hbM, haC, hbC, haP, hbP, fun z hz => by
    rw [haV, hbV]
    simpa only [sourceOnUse_value D left hz, sourceOnUse_value D right hz] using hdefect hz⟩

/-- One formal derivative contribution with a direct extended-word source and
the two actual source factors of a weighted owning-symbol term.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem derivative_step {E₁ E₂ : PacketEvaluation C T} (D : Set ℂ)
    (direct : PacketSource E sign j H) (ofTail : PacketSource E₁ sign j H)
    (ofSymbol : PacketSource E₂ sign j H)
    (tail symbol out : ℂ → ℂ) (weight : ℂ) (keep K : ℝ)
    (hk : 0 < keep) (hk₁ : keep ≤ 1)
    (ht : SourceMultiplierBound (sourceOnUse D ofTail) (fun z => weight * symbol z) keep K)
    (hs : SourceMultiplierBound (sourceOnUse D ofSymbol) (fun z => weight * tail z) keep K)
    (hdefect : Set.EqOn out (fun z => direct.value z +
      (weight * symbol z * ofTail.value z + weight * tail z * ofSymbol.value z)) D) :
    ∃ (a : PacketSource E₁ sign j H) (b : PacketSource E₂ sign j H),
      a.mechanism = ofTail.mechanism ∧ b.mechanism = ofSymbol.mechanism ∧
      a.cost = ofTail.cost ∧ b.cost = ofSymbol.cost ∧
      a.precision = keep * ofTail.precision ∧ b.precision = keep * ofSymbol.precision ∧
      Set.EqOn out (fun z => direct.value z + (a.value z + b.value z)) D := by
  have hmix : Set.EqOn (fun z => out z - direct.value z)
      (fun z => weight * symbol z * ofTail.value z + weight * tail z * ofSymbol.value z) D := by
    intro z hz
    dsimp only
    rw [hdefect hz, add_sub_cancel_left]
  obtain ⟨a, b, haM, hbM, haC, hbC, haP, hbP, hab⟩ :=
    product_step D ofTail ofSymbol (fun z => weight * tail z)
      (fun z => weight * symbol z) (fun z => out z - direct.value z) keep K hk hk₁ ht hs hmix
  exact ⟨a, b, haM, hbM, haC, hbC, haP, hbP, fun z hz => by
    simpa only [add_sub_cancel_left] using (sub_eq_iff_eq_add.mp (hab hz)).trans (add_comm _ _)⟩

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

/-- Choose one loss level and threshold for the finite family of multipliers,
after reserving the fixed current-level contribution at joins.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–453. -/
theorem choose_source_multiplier_bounds {ι : Type} (A : ControlledPacketTests F b R ι)
    {σ : ι → Type} {Eₛ : ∀ i, σ i → PacketEvaluation C (A.test i)}
    {sign : ∀ i, σ i → Bool} {band : ∀ i, σ i → Fin m}
    (s : ∀ i q, PacketSource (Eₛ i q) (sign i q) (band i q) H)
    (factor : ∀ i, σ i → ℂ → ℂ) (currentLoss : ∀ i, σ i → ℂ → ℝ)
    {p₀ l₀ keep ρ : ℝ}
    (hp₀ : 0 < p₀) (hl₀ : 0 < l₀) (hl₁ : l₀ ≤ 1) (hm : 0 < 1 - keep - ρ)
    (hp : ∀ i q, p₀ ≤ (s i q).precision) (hl : ∀ i q, l₀ ≤ (s i q).costLower)
    (hcurrent : ∀ i q z, z ∈ ((A.test i).geometry.room (sign i q) (band i q)).domain →
      H.Ready (A.test i).path z.re → (s i q).value z ≠ 0 →
      currentLoss i q z ≤ ρ * (s i q).precision * (s i q).cost z)
    (h : SourceMultiplierLossEvent A
      (fun i q => {z ∈ ((A.test i).geometry.room (sign i q) (band i q)).domain |
        H.Ready (A.test i).path z.re ∧ (s i q).value z ≠ 0})
      (fun i q => sourceLossScale (s i q)) currentLoss factor) :
    ∃ K : ℝ, ∃ G : RateThreshold m,
      0 ≤ K ∧ (∀ e ∈ G.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i q z, z ∈ ((A.test i).geometry.room (sign i q) (band i q)).domain →
        H.Ready (A.test i).path z.re → G.Ready (A.test i).path z.re →
        (s i q).value z ≠ 0 →
        logPlusNorm (factor i q z) ≤ (1 - keep) * (s i q).precision * (s i q).cost z + K := by
  obtain ⟨K, G, hexpr, hcontrol⟩ := h _ (mul_pos (mul_pos hm hp₀) hl₀)
  obtain ⟨hK, hpoint⟩ := hcontrol K G le_rfl (fun _ he => he)
  exact ⟨K, G, hK, hexpr, fun i q z hz hh hg hs =>
    multiplier_bound_of_budgets hm.le hp₀.le (hp i q) ((s i q).cost_positive z hz hh hs).le
      (sourceLossScale_le (s i q) hl₀.le hl₁ (hl i q) hz hh hs) (hcurrent i q z hz hh hs)
      (hpoint i q z ⟨hz, hh, hs⟩ hg)⟩

end Hilbert16.Blueprint
