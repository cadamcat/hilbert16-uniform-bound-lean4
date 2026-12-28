import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveLiftedJets
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Uniform constants from sequences of points

There are finitely many rate and gap expressions, so the thresholds which put all of them at one level `q` are cofinal
among the common far thresholds. A bound which holds, with some constant, eventually along every sequence of points
ready at these levels holds with one constant at all points ready at one level: otherwise a sequence violating the
bound with constants tending to infinity contradicts it. This is how the constants of the separation argument, chosen
for one family through a sequence of points, become constants for all members and points.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:46–77,540–558`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- All rate and gap expressions: the band logarithms and speeds, and the gaps of two logarithms or two speeds. -/
def allRateGapExpressions (m : ℕ) : List (RateExpression m) :=
  List.ofFn (fun j : Fin m => RateExpression.logarithm j) ++ List.ofFn (fun j : Fin m => RateExpression.speed j) ++
    ((List.finRange m).flatMap fun i => (List.finRange m).filterMap fun j =>
      if i < j then some (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) else none) ++
    ((List.finRange m).flatMap fun i => (List.finRange m).filterMap fun j =>
      if i < j then some (.add (.speed i) (.mul (.constant (-1)) (.speed j))) else none)

theorem mem_allRateGapExpressions {e : RateExpression m} (h : RateGapExpression e) :
    e ∈ allRateGapExpressions m := by
  unfold allRateGapExpressions
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
    exact List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [hij]⟩
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
    exact List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [hij]⟩

theorem rateGap_of_mem_allRateGapExpressions {e : RateExpression m} (h : e ∈ allRateGapExpressions m) :
    RateGapExpression e := by
  unfold allRateGapExpressions at h
  simp only [List.mem_append, List.mem_ofFn, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_filterMap] at h
  rcases h with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, j, hj⟩) | ⟨i, j, hj⟩
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · split_ifs at hj with hij
    · cases hj
      exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))
  · split_ifs at hj with hij
    · cases hj
      exact Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩))

/-- The threshold which puts every rate and gap expression at the level `q`. -/
def rateGapLevelThreshold (m : ℕ) (q : ℝ) : RateThreshold m :=
  ⟨(allRateGapExpressions m).map fun e => (e, q)⟩

theorem rateGapLevelThreshold_commonFar {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (q : ℝ) : CommonFar A (rateGapLevelThreshold m q) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact rateGap_of_mem_allRateGapExpressions hd

theorem le_foldr_max (l : List ℝ) (x : ℝ) (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y rest ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | tail
    · exact le_max_left _ _
    · exact (ih tail).trans (le_max_right _ _)

/-- The level thresholds are cofinal among the thresholds of rate and gap expressions. -/
theorem exists_level_ready {H : RateThreshold m} (rateGap : ∀ e ∈ H.comparisons, RateGapExpression e.1) :
    ∃ q₀ : ℝ, ∀ q, q₀ ≤ q → ∀ (P : FreePath F) (u : ℝ), (rateGapLevelThreshold m q).Ready P u → H.Ready P u := by
  refine ⟨(H.comparisons.map Prod.snd).foldr max 0, fun q hq P u ready e he => ?_⟩
  have value : e.2 ≤ (H.comparisons.map Prod.snd).foldr max 0 :=
    le_foldr_max _ _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  have := ready (e.1, q) (List.mem_map.mpr ⟨e.1, mem_allRateGapExpressions (rateGap e he), rfl⟩)
  change q ≤ e.1.eval P u at this
  linarith

/-- A bound monotone in its constant which holds, with some constant, eventually along every sequence of admitted points
ready at the levels `q` holds with one constant at every admitted point ready at one level.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:540–558`. -/
theorem uniform_of_sequences {ι : Type} (path : ι → FreePath F) (admitted : ι → ℂ → Prop)
    (good : ℝ → ι → ℂ → Prop) (mono : ∀ K K' i z, K ≤ K' → good K i z → good K' i z)
    (sequences : ∀ (i : ℕ → ι) (z : ℕ → ℂ), (∀ q, admitted (i q) (z q)) →
      (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (path (i q)) (z q).re) →
      ∃ K : ℝ, ∀ᶠ q in atTop, good K (i q) (z q)) :
    ∃ (K : ℝ) (q₀ : ℕ), ∀ i z, admitted i z → (rateGapLevelThreshold m q₀).Ready (path i) z.re → good K i z := by
  by_contra none
  push_neg at none
  choose i z hadm hready hbad using fun q : ℕ => none q q
  obtain ⟨K, eventually⟩ := sequences i z hadm hready
  obtain ⟨q, hq, hgood⟩ := (eventually.and (eventually_ge_atTop ⌈K⌉₊)).exists
  exact hbad q (mono K q (i q) (z q) ((Nat.le_ceil K).trans (by exact_mod_cast hgood)) hq)

#print axioms mem_allRateGapExpressions
#print axioms rateGapLevelThreshold_commonFar
#print axioms exists_level_ready
#print axioms uniform_of_sequences

end Hilbert16.CleanRoom
