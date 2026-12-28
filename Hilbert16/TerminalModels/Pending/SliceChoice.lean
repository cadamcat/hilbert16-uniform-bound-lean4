import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalModels.Pending.DefinableChoice
import Hilbert16.TerminalModels.Pending.SliceChoice.Choice
import Hilbert16.TerminalModels.Pending.SliceChoice.LocalChart
/-! # A definable choice of two realized states at one clock -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

private theorem globallySubanalytic_eq {n : ℕ} {S : Set (Space n)} {f g : Space n → ℝ}
    (hf : GloballySubanalyticOn S f) (hg : GloballySubanalyticOn S g) :
    GloballySubanalytic {w | w ∈ S ∧ f w = g w} := by
  have h := (hf.inter hg).projection
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last]
  constructor
  · rintro ⟨hwS, hfg⟩
    exact ⟨f w, ⟨hwS, rfl⟩, ⟨hwS, hfg⟩⟩
  · rintro ⟨t, ⟨hwS, htf⟩, ⟨-, htg⟩⟩
    exact ⟨hwS, htf.symm.trans htg⟩

private theorem globallySubanalyticOn_mono {n : ℕ}
    {S T : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn T f) (hS : GloballySubanalytic S)
    (hST : S ⊆ T) : GloballySubanalyticOn S f := by
  have hdomain : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ S} := by
    simpa only [Fin.init_def] using hS.coordinatePreimage Fin.castSucc
  unfold GloballySubanalyticOn
  convert hdomain.inter hf using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hz, hvalue⟩
    exact ⟨hz, hST hz, hvalue⟩
  · rintro ⟨hz, _, hvalue⟩
    exact ⟨hz, hvalue⟩

private def idx_u (a : ℕ) : Fin (a + 2) → Fin (a + 4) :=
  Fin.addCases (fun i => Fin.castAdd 4 i) (fun j => Fin.natAdd a (Fin.castAdd 2 j))

private def idx_v (a : ℕ) : Fin (a + 2) → Fin (a + 4) :=
  Fin.addCases (fun i => Fin.castAdd 4 i) (fun j => Fin.natAdd a (Fin.natAdd 2 j))

private theorem append_comp_idx_u (p : Space a) (y : Space 4) :
    (Fin.append p y) ∘ idx_u a = Fin.append p (fun j : Fin 2 => y (Fin.castAdd 2 j)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Function.comp_apply, idx_u, Fin.addCases_left, Fin.append_left]
  · simp only [Function.comp_apply, idx_u, Fin.addCases_right, Fin.append_right]

private theorem append_comp_idx_v (p : Space a) (y : Space 4) :
    (Fin.append p y) ∘ idx_v a = Fin.append p (fun j : Fin 2 => y (Fin.natAdd 2 j)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Function.comp_apply, idx_v, Fin.addCases_left, Fin.append_left]
  · simp only [Function.comp_apply, idx_v, Fin.addCases_right, Fin.append_right]

private theorem coordinate_clock_definable (Q : ScalarIdentityPiece A) :
    GloballySubanalyticOn Q.region (fun x => (Q.coordinate x).1) := by
  have h := Q.coordinate_definable 0
  have h0 : (fun x => if (0 : Fin 2) = 0 then (Q.coordinate x).1 else (Q.coordinate x).2) =
      (fun x => (Q.coordinate x).1) := by
    ext x
    simp
  rwa [h0] at h

private theorem coordinate_state_definable (Q : ScalarIdentityPiece A) :
    GloballySubanalyticOn Q.region (fun x => (Q.coordinate x).2) := by
  have h := Q.coordinate_definable 1
  have h1 : (fun x => if (1 : Fin 2) = 0 then (Q.coordinate x).1 else (Q.coordinate x).2) =
      (fun x => (Q.coordinate x).2) := by
    ext x
    have : (1 : Fin 2) ≠ 0 := by decide
    simp [this]
  rwa [h1] at h

/- Proof sketch. Let `T ⊆ Space (a + 4)` be the set of `Fin.append p y` with
`y : Space 4` such that `u = Fin.append p ![y 0, y 1]` and
`v = Fin.append p ![y 2, y 3]` lie in `Q.region`,
`(Q.coordinate u).1 = (Q.coordinate v).1` and
`(Q.coordinate u).2 ≠ (Q.coordinate v).2`. It is globally subanalytic:
`u` and `v` are linear (coordinate) maps of the point, so membership is a
preimage of `Q.region_definable` (`GloballySubanalytic.preimage_of_coordinatewise`
or `affinePreimage`); the clock and state of `u`, `v` are definable on these
preimages (`Q.coordinate_definable` with `GloballySubanalyticOn.comp`), and the
equality/inequality loci of definable functions are definable
(`GloballySubanalyticOn.sign_preimage` or the zero locus of the difference and
its complement). `exists_definable_choice` (`n = a`, `m = 4`) gives `σ`; put
`σ₀ p = ![σ p 0, σ p 1]`, `σ₁ p = ![σ p 2, σ p 3]`. For `x ∈ Q.region`,
`exists_same_clock_point` gives `x'`, so the fiber of `p x` in `T` is
nonempty (use `x` and `x'`, written as `Fin.append (p x) _` by
`Fin.append_castAdd_natAdd`). -/
/-- Two definable parameter sections pick, over every parameter fiber of a
piece, two realized points with the same clock and different states.
Source: 09-subdivision.tex:50–67,78–105. -/
theorem exists_definable_slice_pair (Q : ScalarIdentityPiece A) :
    ∃ σ₀ σ₁ : Space a → Space 2,
      (∀ i, GloballySubanalyticOn univ (fun p => σ₀ p i)) ∧
      (∀ i, GloballySubanalyticOn univ (fun p => σ₁ p i)) ∧
      ∀ x ∈ Q.region,
        let p : Space a := fun i => x (Fin.castAdd 2 i)
        Fin.append p (σ₀ p) ∈ Q.region ∧ Fin.append p (σ₁ p) ∈ Q.region ∧
          (Q.coordinate (Fin.append p (σ₀ p))).1 = (Q.coordinate (Fin.append p (σ₁ p))).1 ∧
          (Q.coordinate (Fin.append p (σ₀ p))).2 ≠ (Q.coordinate (Fin.append p (σ₁ p))).2 := by
  let Ru : Set (Space (a + 4)) := {w | w ∘ idx_u a ∈ Q.region}
  let Rv : Set (Space (a + 4)) := {w | w ∘ idx_v a ∈ Q.region}
  have hRu : GloballySubanalytic Ru := Q.region_definable.coordinatePreimage (idx_u a)
  have hRv : GloballySubanalytic Rv := Q.region_definable.coordinatePreimage (idx_v a)
  have hRuv : GloballySubanalytic (Ru ∩ Rv) := hRu.inter hRv

  have hclock := coordinate_clock_definable Q
  have hstate := coordinate_state_definable Q

  have h_cu := globallySubanalyticOn_mono
    (hclock.coordinatePreimage (idx_u a)) hRuv (inter_subset_left (s := Ru) (t := Rv))
  have h_cv := globallySubanalyticOn_mono
    (hclock.coordinatePreimage (idx_v a)) hRuv (inter_subset_right (s := Ru) (t := Rv))

  let T_clock : Set (Space (a + 4)) :=
    {w | w ∈ Ru ∩ Rv ∧ (Q.coordinate (w ∘ idx_u a)).1 = (Q.coordinate (w ∘ idx_v a)).1}
  have hT_clock : GloballySubanalytic T_clock := globallySubanalytic_eq h_cu h_cv

  have h_su := globallySubanalyticOn_mono
    (hstate.coordinatePreimage (idx_u a)) hT_clock (fun w hw => hw.1.1)
  have h_sv := globallySubanalyticOn_mono
    (hstate.coordinatePreimage (idx_v a)) hT_clock (fun w hw => hw.1.2)

  let T_same : Set (Space (a + 4)) :=
    {w | w ∈ T_clock ∧ (Q.coordinate (w ∘ idx_u a)).2 = (Q.coordinate (w ∘ idx_v a)).2}
  have hT_same : GloballySubanalytic T_same := globallySubanalytic_eq h_su h_sv

  let T : Set (Space (a + 4)) := T_clock \ T_same
  have hT : GloballySubanalytic T := hT_clock.inter hT_same.compl

  obtain ⟨σ, hσ, hσprop⟩ := SliceChoice.choice (n := a) (m := 4) (T := T) hT
  let σ₀ : Space a → Space 2 := fun p j => σ p (Fin.castAdd 2 j)
  let σ₁ : Space a → Space 2 := fun p j => σ p (Fin.natAdd 2 j)
  refine ⟨σ₀, σ₁, fun i => hσ (Fin.castAdd 2 i), fun i => hσ (Fin.natAdd 2 i), ?_⟩

  intro x hx
  let p : Space a := fun i => x (Fin.castAdd 2 i)
  obtain ⟨x', hx'reg, hx'p, hx'clock, hx'state⟩ := SliceChoice.same_clock Q hx
  let u_tail : Space 2 := fun j => x (Fin.natAdd a j)
  let v_tail : Space 2 := fun j => x' (Fin.natAdd a j)
  let y : Space 4 := Fin.append u_tail v_tail
  let w : Space (a + 4) := Fin.append p y

  have hwu : w ∘ idx_u a = x := by
    have h1 := append_comp_idx_u (a := a) p y
    have h2 : (fun j : Fin 2 => y (Fin.castAdd 2 j)) = u_tail := by
      ext j
      exact Fin.append_left u_tail v_tail j
    rw [h2] at h1
    have h3 : Fin.append p u_tail = x := by
      change Fin.append (fun i => x (Fin.castAdd 2 i)) (fun j => x (Fin.natAdd a j)) = x
      exact Fin.append_castAdd_natAdd
    exact h1.trans h3

  have hwv : w ∘ idx_v a = x' := by
    have h1 := append_comp_idx_v (a := a) p y
    have h2 : (fun j : Fin 2 => y (Fin.natAdd 2 j)) = v_tail := by
      ext j
      exact Fin.append_right u_tail v_tail j
    rw [h2] at h1
    have h3 : Fin.append p v_tail = x' := by
      change Fin.append (fun i => x (Fin.castAdd 2 i)) (fun j => x' (Fin.natAdd a j)) = x'
      rw [← hx'p]
      exact Fin.append_castAdd_natAdd
    exact h1.trans h3

  have hw_clock : w ∈ T_clock := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change w ∘ idx_u a ∈ Q.region
      rw [hwu]
      exact hx
    · change w ∘ idx_v a ∈ Q.region
      rw [hwv]
      exact hx'reg
    · rw [hwu, hwv]
      exact hx'clock.symm

  have hw_not_same : w ∉ T_same := by
    intro hwsame
    have heq := hwsame.2
    rw [hwu, hwv] at heq
    exact hx'state.symm heq

  have hwT : w ∈ T := ⟨hw_clock, hw_not_same⟩
  have hσT : Fin.append p (σ p) ∈ T := hσprop p y hwT

  let w_σ := Fin.append p (σ p)
  have hwσ_clock : w_σ ∈ T_clock := hσT.1
  have hwσ_not_same : w_σ ∉ T_same := hσT.2

  have hwσ_u : w_σ ∘ idx_u a = Fin.append p (σ₀ p) := append_comp_idx_u (a := a) p (σ p)
  have hwσ_v : w_σ ∘ idx_v a = Fin.append p (σ₁ p) := append_comp_idx_v (a := a) p (σ p)

  refine ⟨?_, ?_, ?_, ?_⟩
  · have hu_reg := hwσ_clock.1.1
    change w_σ ∘ idx_u a ∈ Q.region at hu_reg
    rwa [hwσ_u] at hu_reg
  · have hv_reg := hwσ_clock.1.2
    change w_σ ∘ idx_v a ∈ Q.region at hv_reg
    rwa [hwσ_v] at hv_reg
  · have hclk := hwσ_clock.2
    rwa [hwσ_u, hwσ_v] at hclk
  · intro hstate_eq
    apply hwσ_not_same
    refine ⟨hwσ_clock, ?_⟩
    rwa [hwσ_u, hwσ_v]

end Hilbert16.TerminalModels
