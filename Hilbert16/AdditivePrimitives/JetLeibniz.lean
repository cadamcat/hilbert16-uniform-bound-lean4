import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The Leibniz rule for coordinate jets

The jet of a product along a word of coordinate directions is the sum, over
all subsets of positions of the word, of the jet of the first factor along the
selected positions times the jet of the second factor along the remaining
positions. Both selections keep the order of the word.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators

private theorem finset_univ_succ (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem finset_univ_diff_map_succ {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ : Finset (Fin (n + 1))) \ s.map (Fin.succEmb n) =
      insert 0 (((Finset.univ : Finset (Fin n)) \ s).map (Fin.succEmb n)) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem finset_univ_diff_insert_map_succ {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ : Finset (Fin (n + 1))) \ insert 0 (s.map (Fin.succEmb n)) =
      ((Finset.univ : Finset (Fin n)) \ s).map (Fin.succEmb n) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem filter_fin_succ {n : ℕ} (s : Finset (Fin n)) :
    List.filter (fun j : Fin (n + 1) => j ∈ s.map (Fin.succEmb n))
      (List.map Fin.succ (List.finRange n)) =
    List.map Fin.succ (List.filter (fun j : Fin n => j ∈ s) (List.finRange n)) := by
  rw [List.filter_map]
  apply congrArg (List.map Fin.succ)
  apply List.filter_congr
  intro j hj
  simp [Finset.mem_map]

private theorem filter_fin_insert_succ {n : ℕ} (s : Finset (Fin n)) :
    List.filter (fun j : Fin (n + 1) => j ∈ insert 0 (s.map (Fin.succEmb n)))
      (List.map Fin.succ (List.finRange n)) =
    List.map Fin.succ (List.filter (fun j : Fin n => j ∈ s) (List.finRange n)) := by
  rw [List.filter_map]
  apply congrArg (List.map Fin.succ)
  apply List.filter_congr
  intro j hj
  simp [Finset.mem_map]

private theorem selectedJetWord_succ {m : ℕ} {word : List (Fin m)}
    (i : Fin m) (s : Finset (Fin word.length)) :
    selectedJetWord (i :: word) (s.map (Fin.succEmb word.length)) =
      selectedJetWord word s := by
  unfold selectedJetWord
  simp only [List.length_cons]
  rw [List.finRange_succ, List.filter_cons]
  have hz : decide ((0 : Fin (word.length + 1)) ∈ s.map (Fin.succEmb word.length)) = false := by
    simp
  simp only [hz, Bool.false_eq_true, ite_false]
  rw [filter_fin_succ, List.map_map]
  apply List.map_congr_left
  intro j hj
  simp

private theorem selectedJetWord_insert_zero {m : ℕ} {word : List (Fin m)}
    (i : Fin m) (s : Finset (Fin word.length)) :
    selectedJetWord (i :: word) (insert 0 (s.map (Fin.succEmb word.length))) =
      i :: selectedJetWord word s := by
  unfold selectedJetWord
  simp only [List.length_cons]
  rw [List.finRange_succ, List.filter_cons]
  have hz : decide ((0 : Fin (word.length + 1)) ∈ insert 0 (s.map (Fin.succEmb word.length))) = true := by
    simp
  simp only [hz, ite_true]
  rw [filter_fin_insert_succ]
  simp only [List.map_cons, List.get_cons_zero]
  rw [List.map_map]
  congr 1

private theorem sum_powerset_map {α β M : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommMonoid M] (e : α ↪ β) (s : Finset α) (F : Finset β → M) :
    ∑ t ∈ s.powerset, F (t.map e) = ∑ t ∈ (s.map e).powerset, F t := by
  classical
  refine Finset.sum_bij (fun t ht => t.map e) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_powerset.mpr ((Finset.map_subset_map).2 (Finset.mem_powerset.mp ht))
  · intro t₁ ht₁ t₂ ht₂ h
    exact Finset.map_injective e h
  · intro u hu
    refine ⟨s.filter (fun a => e a ∈ u), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext b
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨haS, hau⟩, hab⟩
      rw [← hab]
      exact hau
    · intro hb
      have hsub : u ⊆ s.map e := Finset.mem_powerset.mp hu
      rcases Finset.mem_map.mp (hsub hb) with ⟨a, haS, rfl⟩
      exact ⟨a, ⟨haS, hb⟩, rfl⟩
  · intro t ht
    rfl

private theorem coordDeriv_mul {m : ℕ} {f g : ComplexSpace m → ℂ} {z : ComplexSpace m}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (i : Fin m) :
    coordDeriv i (fun y => f y * g y) z =
      f z * coordDeriv i g z + g z * coordDeriv i f z := by
  unfold coordDeriv
  change (fderiv ℂ (f * g) z) (Pi.single i 1) =
    f z * (fderiv ℂ g z) (Pi.single i 1) + g z * (fderiv ℂ f z) (Pi.single i 1)
  rw [fderiv_mul hf hg]
  simp [smul_eq_mul]

variable {m : ℕ} {U : Set (ComplexSpace m)}

/-- Leibniz rule for jets of products of analytic functions. -/
theorem complexProfileJet_mul (hU : IsOpen U) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (word : List (Fin m))
    {z : ComplexSpace m} (hz : z ∈ U) :
    Elimination.complexProfileJet word (fun y => f y * g y) z =
      ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        Elimination.complexProfileJet (selectedJetWord word s) f z *
          Elimination.complexProfileJet (selectedJetWord word (Finset.univ \ s)) g z := by
  induction word generalizing z with
  | nil =>
      simp [Elimination.complexProfileJet, selectedJetWord]
  | cons i rest ih =>
      let positions : Finset (Finset (Fin rest.length)) :=
        (Finset.univ : Finset (Fin rest.length)).powerset
      let jetF : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        Elimination.complexProfileJet (selectedJetWord rest s) f y
      let jetG : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        Elimination.complexProfileJet (selectedJetWord rest ((Finset.univ : Finset (Fin rest.length)) \ s)) g y
      let jetProduct : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        jetF s y * jetG s y
      let rhsTerm : Finset (Fin (rest.length + 1)) → ℂ := fun s =>
        Elimination.complexProfileJet (selectedJetWord (i :: rest) s) f z *
          Elimination.complexProfileJet
            (selectedJetWord (i :: rest) ((Finset.univ : Finset (Fin (rest.length + 1))) \ s)) g z
      have heq : Elimination.complexProfileJet rest (fun y => f y * g y) =ᶠ[𝓝 z]
          fun y => ∑ s ∈ positions, jetProduct s y := by
        filter_upwards [hU.mem_nhds hz] with y hy
        simpa [positions, jetF, jetG, jetProduct] using ih hy
      have hjetF : ∀ s, DifferentiableAt ℂ (jetF s) z := by
        intro s
        exact (analyticOnNhd_jet hf (selectedJetWord rest s) z hz).differentiableAt
      have hjetG : ∀ s, DifferentiableAt ℂ (jetG s) z := by
        intro s
        exact (analyticOnNhd_jet hg
          (selectedJetWord rest ((Finset.univ : Finset (Fin rest.length)) \ s)) z hz).differentiableAt
      have hcoord :
          coordDeriv i (fun y => ∑ s ∈ positions, jetProduct s y) z =
            ∑ s ∈ positions,
              (jetF s z * coordDeriv i (jetG s) z +
                jetG s z * coordDeriv i (jetF s) z) := by
        change coordDeriv i (fun y => ∑ s ∈ positions, (jetF s * jetG s) y) z = _
        rw [coordDeriv_sum positions (fun s hs => (hjetF s).mul (hjetG s)) i]
        refine Finset.sum_congr rfl ?_
        intro s hs
        exact coordDeriv_mul (hjetF s) (hjetG s) i
      have hsplit :
          (∑ s ∈ (Finset.univ : Finset (Fin (rest.length + 1))).powerset, rhsTerm s) =
            ∑ s ∈ positions,
              (jetF s z * coordDeriv i (jetG s) z +
                jetG s z * coordDeriv i (jetF s) z) := by
        rw [finset_univ_succ, Finset.sum_powerset_insert (by simp)]
        rw [← sum_powerset_map (Fin.succEmb rest.length)
          (Finset.univ : Finset (Fin rest.length)) rhsTerm]
        rw [← sum_powerset_map (Fin.succEmb rest.length)
          (Finset.univ : Finset (Fin rest.length)) (fun s => rhsTerm (insert 0 s))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro s hs
        simp only [rhsTerm]
        rw [finset_univ_diff_map_succ, finset_univ_diff_insert_map_succ]
        rw [selectedJetWord_succ (word := rest) i s,
          selectedJetWord_insert_zero (word := rest) i ((Finset.univ : Finset (Fin rest.length)) \ s),
          selectedJetWord_insert_zero (word := rest) i s,
          selectedJetWord_succ (word := rest) i (Finset.univ \ s)]
        simp only [complexProfileJet_cons]
        ring
      calc
        Elimination.complexProfileJet (i :: rest) (fun y => f y * g y) z =
            coordDeriv i (Elimination.complexProfileJet rest (fun y => f y * g y)) z := by
          rw [complexProfileJet_cons]
        _ = coordDeriv i (fun y => ∑ s ∈ positions, jetF s y * jetG s y) z := by
          change coordDeriv i (Elimination.complexProfileJet rest (fun y => f y * g y)) z =
            coordDeriv i (fun y => ∑ s ∈ positions, jetProduct s y) z
          unfold coordDeriv
          rw [heq.fderiv_eq]
        _ = ∑ s ∈ positions,
              (jetF s z * coordDeriv i (jetG s) z +
                jetG s z * coordDeriv i (jetF s) z) := hcoord
        _ = ∑ s ∈ (Finset.univ : Finset (Fin (rest.length + 1))).powerset, rhsTerm s :=
              hsplit.symm

end Hilbert16.AdditivePrimitives
