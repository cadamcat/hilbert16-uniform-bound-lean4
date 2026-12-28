import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideWords
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
/-! # The free decay inside the contours from a decay supply

After a free derivative with earliest free index `l`, every nonzero term of the cleaned zero-prefix packet at a band
`j ≤ l` has a strict positive first index `r` between `j` and the node of `l`, and separation bounds the jet by
`K exp (-c Re Z_r)` (named premise, along subsequences of ready inside points). At points ready at the level `q`, the
band logarithms are at least `q` and decrease along the bands by at least `q`, so `f_r ≥ f_l ≥ 0`; the retained
buffer gives `Re Z_r ≥ exp f_r / (1 + f_r) ^ N`. This beats `exp (weight f_l)` for every fixed weight.
Source: `04-calculus.tex:577–605`; `02-flags.tex:602–630`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {Lf Lc : ℝ}

/-- At the level `q` every band logarithm is at least `q`. -/
theorem rateGapLevelThreshold_log_ge {P : FreePath F} {u q : ℝ} (ready : (rateGapLevelThreshold m q).Ready P u) (j : Fin m) :
    q ≤ P.referenceLog j u := by
  have h := ready (RateExpression.logarithm j, q)
    (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (Or.inl ⟨j, rfl⟩), rfl⟩)
  simpa [RateExpression.eval] using h

/-- At the level `q` an earlier band logarithm exceeds a later one by at least `q`. -/
theorem rateGapLevelThreshold_gap_ge {P : FreePath F} {u q : ℝ} (ready : (rateGapLevelThreshold m q).Ready P u) {i j : Fin m}
    (hij : i < j) : q ≤ P.referenceLog i u - P.referenceLog j u := by
  have h := ready (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), q)
    (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))), rfl⟩)
  simp only [RateExpression.eval] at h
  linarith

#print axioms rateGapLevelThreshold_log_ge
#print axioms rateGapLevelThreshold_gap_ge

/-- A decay `K exp (-c S)` with `S ≥ exp f / (1 + f) ^ N` beats `exp (w g)` for `0 ≤ g ≤ f` once `f` is large. -/
theorem exists_log_absorb (N : ℕ) (K w : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ F₀ : ℝ, ∀ f g S : ℝ, F₀ ≤ f → g ≤ f → 0 ≤ g → Real.exp f / (1 + f) ^ N ≤ S →
      Real.exp (w * g) * (K * Real.exp (-c * S)) ≤ η := by
  set M : ℝ := max 0 (Real.log ((|K| + 1) / η)) with hMdef
  set F₁ : ℝ := ((N + 2 : ℕ) : ℝ) + ((N + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) + 1)
  set F₂ : ℝ := (|w| + M + 1) / c
  refine ⟨max (max F₁ F₂) 1, fun f g S hf hgf hg hS => ?_⟩
  have hf1 : 1 ≤ f := (le_max_right _ _).trans hf
  have hfF1 : F₁ ≤ f := ((le_max_left _ _).trans (le_max_left _ _)).trans hf
  have hfF2 : F₂ ≤ f := ((le_max_right _ _).trans (le_max_left _ _)).trans hf
  have hpow : (1 + f) ^ (N + 2) ≤ Real.exp f :=
    Hilbert16.ExponentialMonomial.one_add_pow_le_exp_of_ge (N + 2) (by linarith) hfF1
  have hbase : 0 < (1 + f) ^ N := pow_pos (by linarith) _
  have hsq : (1 + f) ^ 2 ≤ Real.exp f / (1 + f) ^ N := by
    rw [le_div_iff₀ hbase]
    calc (1 + f) ^ 2 * (1 + f) ^ N = (1 + f) ^ (N + 2) := by ring
      _ ≤ Real.exp f := hpow
  have hS2 : (1 + f) ^ 2 ≤ S := hsq.trans hS
  have hcF : |w| + M + 1 ≤ c * f := by
    have h := hfF2
    rw [div_le_iff₀ hc] at h
    linarith
  have hM0 : 0 ≤ M := le_max_left _ _
  have key : w * g + -c * S ≤ -M := by
    have h1 : w * g ≤ |w| * f :=
      (mul_le_mul_of_nonneg_right (le_abs_self w) hg).trans (mul_le_mul_of_nonneg_left hgf (abs_nonneg w))
    have h2 : c * (1 + f) ^ 2 ≤ c * S := mul_le_mul_of_nonneg_left hS2 hc.le
    have h3 : (|w| + M + 1) * f ≤ c * f * f := by
      have := mul_le_mul_of_nonneg_right hcF (by linarith : (0 : ℝ) ≤ f)
      linarith
    have h4 : c * f * f ≤ c * (1 + f) ^ 2 := by nlinarith
    nlinarith
  have hexpM : (|K| + 1) / η ≤ Real.exp M :=
    calc (|K| + 1) / η = Real.exp (Real.log ((|K| + 1) / η)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (le_max_right _ _)
  have hprod : (|K| + 1) * Real.exp (-M) ≤ η := by
    have h := (div_le_iff₀ hη).1 hexpM
    calc (|K| + 1) * Real.exp (-M) ≤ Real.exp M * η * Real.exp (-M) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = η := by
          rw [mul_comm (Real.exp M) η, mul_assoc, ← Real.exp_add]
          simp
  calc Real.exp (w * g) * (K * Real.exp (-c * S)) ≤ |Real.exp (w * g) * (K * Real.exp (-c * S))| := le_abs_self _
    _ = |K| * Real.exp (w * g + -c * S) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), Real.exp_add]
        ring
    _ ≤ |K| * Real.exp (-M) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr key) (abs_nonneg K)
    _ ≤ (|K| + 1) * Real.exp (-M) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ η := hprod

#print axioms exists_log_absorb

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The decay supply of the inside points after a free derivative (named premise): along every sequence of inside
points of one side and a band at or before the node of the earliest free index, ready at the levels `q`, a
subsequence has the jets at most `K exp (-c Re Z_r)` for one positive first index `r` between the band and that node.
Source: `04-calculus.tex:588–605`. -/
def InsideFreeDecaySupply (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) (far : RateThreshold m) (Lf : ℝ) :
    Prop :=
  ∀ word ∈ asked.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, j ≤ F.freeNode l ∧ InsidePoint O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead A (i q) (z q)) →
    ∃ (ψ : ℕ → ℕ) (K c : ℝ) (r : Fin m), StrictMono ψ ∧ 0 < c ∧ j ≤ r ∧ r ≤ F.freeNode l ∧
      ∀ q, ‖((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤
        K * Real.exp (-c * (((O.family.test (i (ψ q))).geometry.determination sign j).scale r (z (ψ q))).re)

/-- Along a sequence of inside points of one side and a band at or before the node of the earliest free index, ready
at the levels `q`, a subsequence has the weighted jets eventually below `η`. -/
theorem exists_subseq_free_decay {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (supply : InsideFreeDecaySupply asked O far Lf)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives) {l : Fin k}
    (earliest : EarliestFreeDerivative (F := F) word l) (weight : ℝ) {η : ℝ} (hη : 0 < η) (sign : Bool) (j : Fin m)
    (i : ℕ → ι) (z : ℕ → ℂ) (inside : ∀ q, j ≤ F.freeNode l ∧ InsidePoint O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead A (i q) (z q)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ q in atTop,
      Real.exp (weight * (O.family.test (i (ψ q))).path.referenceLog (F.freeNode l) (z (ψ q)).re) *
        ‖((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ η := by
  obtain ⟨ψ, K, c, r, hψ, hc, hjr, hrl, decay⟩ := supply word hword l earliest sign j i z inside ready lead
  obtain ⟨F₀, absorb⟩ := exists_log_absorb O.family.bufferBound K weight hc hη
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop F₀] with q hq
  set Ot := O.family.test (i (ψ q))
  set u := (z (ψ q)).re
  have hpath : (A.test (i (ψ q))).path.referenceLog = Ot.path.referenceLog := (O.same_inputs (i (ψ q))).2.1
  have readyq := ready (ψ q)
  have hψq : (q : ℝ) ≤ (ψ q : ℝ) := by exact_mod_cast hψ.id_le q
  have logr : (ψ q : ℝ) ≤ Ot.path.referenceLog r u := by
    have := rateGapLevelThreshold_log_ge readyq r
    rwa [hpath] at this
  have logl : (ψ q : ℝ) ≤ Ot.path.referenceLog (F.freeNode l) u := by
    have := rateGapLevelThreshold_log_ge readyq (F.freeNode l)
    rwa [hpath] at this
  have hgf : Ot.path.referenceLog (F.freeNode l) u ≤ Ot.path.referenceLog r u := by
    rcases lt_or_eq_of_le hrl with hlt | heq
    · have := rateGapLevelThreshold_gap_ge readyq hlt
      rw [hpath] at this
      have hnn : (0 : ℝ) ≤ (ψ q : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [heq]
  have hg0 : 0 ≤ Ot.path.referenceLog (F.freeNode l) u := le_trans (Nat.cast_nonneg _) logl
  have room : z (ψ q) ∈ (Ot.geometry.room sign j).domain := (inside (ψ q)).2.1.1
  have buffer := Ot.geometry.retained_buffer sign j r (z (ψ q)) hjr room
  have hscale : Ot.path.scale r u = Real.exp (Ot.path.referenceLog r u) := rfl
  set f := Ot.path.referenceLog r u
  have hf1 : 0 ≤ f := le_trans (Nat.cast_nonneg _) logr
  have hbase : 1 ≤ 1 + f := by linarith
  have hpowle : (1 + f) ^ Ot.geometry.bufferPower ≤ (1 + f) ^ O.family.bufferBound :=
    pow_le_pow_right₀ hbase (O.family.buffer_bound _)
  have hS : Real.exp f / (1 + f) ^ O.family.bufferBound ≤
      ((Ot.geometry.determination sign j).scale r (z (ψ q))).re := by
    refine le_trans ?_ buffer
    rw [hscale]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _) hpowle
  have hjet := decay q
  calc Real.exp (weight * Ot.path.referenceLog (F.freeNode l) u) *
        ‖((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤
      Real.exp (weight * Ot.path.referenceLog (F.freeNode l) u) *
        (K * Real.exp (-c * ((Ot.geometry.determination sign j).scale r (z (ψ q))).re)) :=
        mul_le_mul_of_nonneg_left hjet (Real.exp_pos _).le
    _ ≤ η := absorb f _ _ (hq.trans (hψq.trans logr)) hgf hg0 hS

#print axioms exists_subseq_free_decay

/-- The free decay inside the contours along sequences, from the decay supply. Source: `04-calculus.tex:577–605`. -/
theorem insideFreeSequences_of_supply {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (common : CommonFar A far) (supply : InsideFreeDecaySupply asked O far Lf) :
    InsideFreeSequences asked O Lf := by
  refine ⟨far, common, fun word hword l earliest weight η hη x z inside ready lead => ?_⟩
  have hall : ∀ c : Bool × Fin m, ∀ᶠ q in atTop, (x q).2 = c →
      Real.exp (weight * (O.family.test (x q).1).path.referenceLog (F.freeNode l) (z q).re) *
        ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ ≤ η := by
    intro c
    have key : ∀ (y : ι × Bool × Fin m) (w : ℂ), y.2 = c →
        Real.exp (weight * (O.family.test y.1).path.referenceLog (F.freeNode l) w.re) *
          ‖((O.evaluation y.1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word w‖ ≤ η →
        Real.exp (weight * (O.family.test y.1).path.referenceLog (F.freeNode l) w.re) *
          ‖((O.evaluation y.1).raw y.2.1 ⟨y.2.2.castSucc, 0⟩).jet word w‖ ≤ η := by
      rintro ⟨y₁, y₂⟩ w rfl h
      exact h
    refine eventually_of_further_subsequence (fun q => (x q).2 = c →
      Real.exp (weight * (O.family.test (x q).1).path.referenceLog (F.freeNode l) (z q).re) *
        ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ ≤ η) (fun φ hφ => ?_)
    by_cases hfreq : ∃ᶠ q in atTop, (x (φ q)).2 = c
    · obtain ⟨ψ₀, hψ₀, hc⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hx : ∀ q, x (φ (ψ₀ q)) = ((x (φ (ψ₀ q))).1, c.1, c.2) := fun q => Prod.ext rfl (hc q)
      have insideC : ∀ q, c.2 ≤ F.freeNode l ∧
          InsidePoint O far ((x (φ (ψ₀ q))).1, c.1, c.2) (z (φ (ψ₀ q))) := fun q => by
        have h := inside (φ (ψ₀ q))
        rw [hx q] at h
        exact h
      have readyC : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x (φ (ψ₀ q))).1).path (z (φ (ψ₀ q))).re :=
        fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hφ.comp hψ₀).id_le q) (ready _)
      have leadC : ∀ q : ℕ, Lf ≤ familyLead A (x (φ (ψ₀ q))).1 (z (φ (ψ₀ q))) :=
        fun q => lead _
      obtain ⟨χ, hχ, small⟩ := exists_subseq_free_decay supply hword earliest weight hη c.1 c.2
        (fun q => (x (φ (ψ₀ q))).1) (fun q => z (φ (ψ₀ q))) insideC readyC leadC
      refine ⟨ψ₀ ∘ χ, hψ₀.comp hχ, ?_⟩
      filter_upwards [small] with q hq
      intro hcls
      exact key _ _ hcls hq
    · refine ⟨id, strictMono_id, ?_⟩
      rw [Filter.not_frequently] at hfreq
      filter_upwards [hfreq] with q hq h
      exact absurd h hq
  filter_upwards [Filter.eventually_all.2 hall] with q hq
  exact hq _ rfl

#print axioms insideFreeSequences_of_supply

end Hilbert16.CleanRoom
