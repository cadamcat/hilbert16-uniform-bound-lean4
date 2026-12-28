import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.ReverseWords
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorErrors
/-! # The reverse Taylor error at displaced free inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

theorem coordinateLine_free (w : Fin N) (y : Space (N+K)) (u : ℝ) (i : Fin K) :
    coordinateLine (Fin.castAdd K w) y (-y (Fin.castAdd K w)) u (Fin.natAdd N i) =
      y (Fin.natAdd N i) := by
  have ne : Fin.natAdd N i ≠ Fin.castAdd K w := by
    intro eq
    have sizes := congrArg Fin.val eq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at sizes
    omega
  simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ne, smul_eq_mul,
    mul_zero, add_zero]

theorem coordinateLine_ordinary (w : Fin N) (y : Space (N+K)) (u : ℝ) (j : Fin N) :
    coordinateLine (Fin.castAdd K w) y (-y (Fin.castAdd K w)) u (Fin.castAdd K j) =
      if j = w then (1 - u) * y (Fin.castAdd K w) else y (Fin.castAdd K j) := by
  by_cases eq : j = w
  · subst eq
    simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      if_true]
    ring
  · have ne : Fin.castAdd K j ≠ Fin.castAdd K w := fun h => eq (Fin.castAdd_injective _ _ h)
    simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ne, smul_eq_mul,
      mul_zero, add_zero, if_neg eq]

include ok pos in
/-- At fixed order and depth the differentiated reverse Taylor error is
bounded by a power of the actual transverse coordinate, at every room
point near the base whose free inputs are within a fixed distance of the
anchor's. Source: `05-elimination.tex:264–281,307–317,452–474,495–506`. -/
theorem reverse_near (w : Fin N) (center : c w = 0) (J order requested : ℕ)
    (depth : order < J) (accuracy : requested + order ≤ J) (E : ℝ) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ᶠ a in atTop, ∀ y ∈ ((H.packet f).get ok).core.realDomain,
      (∀ j, dist (y (Fin.castAdd K j)) (c j) < r) →
      (∀ i, |y (Fin.natAdd N i) - B.point a (Fin.natAdd N i)| ≤ E) →
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (fun z => H.value (f.reverseTaylor w J) z -
          H.value f (transverseCenter (Fin.castAdd K w) z)) y‖ ≤
        D * |y (Fin.castAdd K w)| ^ requested := by
  obtain ⟨r₁, C, hr₁, hC, all⟩ := H.jets_near f ok pos (J + order) E
  let R := (H.packet f).get ok
  obtain ⟨r₂, hr₂, sub⟩ :=
    Metric.isOpen_iff.mp R.core.ordinaryDomain_open c R.core.ordinary_contains
  let p := ((N+K : ℕ) : ℝ) + 1
  have large : 1 ≤ p := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨min (min r₁ r₂) 1, p ^ order * ((2 : ℝ) ^ order * C),
    lt_min (lt_min hr₁ hr₂) one_pos, by positivity, ?_⟩
  filter_upwards [all] with a ha y hy near₁ near₂ j hj
  have hr1 : ∀ i, dist (y (Fin.castAdd K i)) (c i) < r₁ := fun i =>
    (near₁ i).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : ∀ i, dist (y (Fin.castAdd K i)) (c i) < r₂ := fun i =>
    (near₁ i).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have unit : |y (Fin.castAdd K w)| ≤ 1 := by
    have d := (near₁ w).le.trans (min_le_right _ _)
    rwa [Real.dist_eq, center, sub_zero] at d
  let line := fun u : ℝ => coordinateLine (Fin.castAdd K w) y (-y (Fin.castAdd K w)) u
  have segOrd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
      dist (line u (Fin.castAdd K i)) (c i) ≤ dist (y (Fin.castAdd K i)) (c i) := by
    intro u hu i
    simp only [line]
    rw [coordinateLine_ordinary]
    split_ifs with eq
    · subst eq
      rw [Real.dist_eq, Real.dist_eq, center, sub_zero, sub_zero, abs_mul]
      have factor : |1 - u| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
        linarith [hu.1]
      exact mul_le_of_le_one_left (abs_nonneg _) factor
    · exact le_rfl
  have segFree : ∀ u, (fun i => line u (Fin.natAdd N i)) = fun i => y (Fin.natAdd N i) :=
    fun u => funext fun i => coordinateLine_free w y u i
  have segRoom : ∀ u ∈ Icc (0 : ℝ) 1, line u ∈ R.core.realDomain := by
    intro u hu
    have hy' := (R.core.real_domain_product y).mp hy
    refine (R.core.real_domain_product (line u)).mpr ⟨sub ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr₂]
      exact fun i => lt_of_le_of_lt (segOrd u hu i) (hr2 i)
    · rw [segFree]
      exact hy'.2
  have segJets : ∀ l ≤ J + order, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ l (H.value f) (line u)‖ ≤ C := by
    intro l hl u hu
    refine ha _ (segRoom u hu) (fun i => lt_of_le_of_lt (segOrd u hu i) (hr1 i)) (fun i => ?_) l hl
    have e := congrFun (segFree u) i
    rw [e]
    exact near₂ i
  have analytic (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :=
    H.analytic_on_room f ok _ (segRoom u hu)
  have an : AnalyticAt ℝ (fun z => H.value (f.reverseTaylor w J) z -
      H.value f (transverseCenter (Fin.castAdd K w) z)) y := by
    rw [H.reverse_value]
    apply analyticAt_reverseTaylorError (Fin.castAdd K w) J
    · simpa only [line, coordinateLine, zero_smul, add_zero] using analytic 0 (by simp)
    · simpa only [line, coordinateLine_to_center] using analytic 1 (by simp)
  have words : ∀ w' : List (Fin (N+K)), w'.length = j →
      |ambientJet w' (fun z => H.value (f.reverseTaylor w J) z -
        H.value f (transverseCenter (Fin.castAdd K w) z)) y| ≤
        (2 : ℝ) ^ order * C * |y (Fin.castAdd K w)| ^ requested := by
    intro w' len
    refine (H.reverse_word_bound f ok w w' J requested (by omega) (by omega) y C hC.le unit
      segRoom (fun l hl u hu => segJets l (by omega) u hu)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity)
  refine (norm_iteratedFDeriv_le_words an j _ (by positivity) words).trans ?_
  have dim : ((N+K : ℕ) : ℝ) ^ j ≤ p ^ order :=
    (pow_le_pow_left₀ (Nat.cast_nonneg (N+K)) (le_add_of_nonneg_right zero_le_one) j).trans
      (pow_le_pow_right₀ large hj)
  calc ((N+K : ℕ) : ℝ) ^ j * ((2 : ℝ) ^ order * C * |y (Fin.castAdd K w)| ^ requested)
      ≤ p ^ order * ((2 : ℝ) ^ order * C * |y (Fin.castAdd K w)| ^ requested) :=
        mul_le_mul_of_nonneg_right dim (by positivity)
    _ = p ^ order * ((2 : ℝ) ^ order * C) * |y (Fin.castAdd K w)| ^ requested := by ring

#print axioms coordinateLine_free
#print axioms coordinateLine_ordinary
#print axioms reverse_near

end Hilbert16.CleanRoom.StageHistory
