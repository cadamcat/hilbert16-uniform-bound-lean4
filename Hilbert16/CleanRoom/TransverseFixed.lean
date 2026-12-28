import Mathlib.Analysis.Calculus.Deriv.Pi
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictJets
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse coordinate of a thin fixed point

Suppose a point has transverse coordinate `w = v^p u`, read at the point
itself, for a strict positive operand `v`. Along the transverse segment from
the zero section to the point, `v` stays bounded and its transverse
derivative is as small as required, by the strict jets near the anchors.
The mean value theorem then bounds `|w|` by `2 |u|` times the `p`-th power
of `v` on the zero section: the width read at the point is comparable to the
width read at its center. Source: `05-elimination.tex:283–302,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

/-- A fixed point `t = φ t * u` of a map whose derivative is small between
`0` and `t` is at most `2 |u| |φ 0|`. -/
theorem abs_fixed_le {φ φ' : ℝ → ℝ} {t u ε : ℝ}
    (hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt φ (φ' s) s)
    (bound : ∀ s ∈ uIcc 0 t, |φ' s| ≤ ε) (small : ε * |u| ≤ 1 / 2)
    (fixed : t = φ t * u) : |t| ≤ 2 * |u| * |φ 0| := by
  have mvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s hs).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact bound s hs) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at mvt
  have h1 : |t| = |φ t| * |u| := by rw [← abs_mul, ← fixed]
  have h2 : |φ t| ≤ |φ 0| + ε * |t| := by
    have := abs_sub_abs_le_abs_sub (φ t) (φ 0)
    linarith
  have h3 : |φ t| * |u| ≤ (|φ 0| + ε * |t|) * |u| :=
    mul_le_mul_of_nonneg_right h2 (abs_nonneg u)
  have h4 : ε * |u| * |t| ≤ 1 / 2 * |t| := mul_le_mul_of_nonneg_right small (abs_nonneg t)
  nlinarith [abs_nonneg t, abs_nonneg u, abs_nonneg (φ 0)]

namespace StageHistory

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- Along a tail, the points of a fixed ordinary ball about the base with
the free inputs of the anchor lie in the room of a packet of the stage. -/
private theorem room_of_anchor_free_of_restriction {Q : PacketCore Tag G N c}
    (B : PacketRegimeWitness (Y 0).core) (cut : PacketRestriction (Y 0).core Q) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ y : Space (N + K),
      (∀ j, dist (y (Fin.castAdd K j)) (c j) < r) →
      (∀ i, y (Fin.natAdd N i) = B.point a (Fin.natAdd N i)) →
      y ∈ Q.realDomain := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp Q.ordinaryDomain_open c
    Q.ordinary_contains
  refine ⟨r, hr, ?_⟩
  filter_upwards [packetRestriction_eventually_mem_regime cut B
    (PacketRequest.nonempty M N K c).some] with a ha y near free
  refine (Q.real_domain_product y).mpr ⟨sub ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hr]
    exact near
  · have h := ((Q.real_domain_product _).mp ha).2
    have e : (fun i => y (Fin.natAdd N i)) = fun i => B.point a (Fin.natAdd N i) := funext free
    rw [e]
    exact h

theorem room_of_anchor_free (g : PacketFormula (d + 1) N M K) (okg : (H.packet g).isSome) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ y : Space (N + K),
      (∀ j, dist (y (Fin.castAdd K j)) (c j) < r) →
      (∀ i, y (Fin.natAdd N i) = B.point a (Fin.natAdd N i)) →
      y ∈ ((H.packet g).get okg).core.realDomain :=
  room_of_anchor_free_of_restriction B (H.packet_result _ (Option.some_get okg).symm).1

variable (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

include ok pos in
/-- At points whose ordinary inputs tend to the base, whose free inputs are
those of the anchors along an index tending to infinity, and whose
transverse coordinate is `v^p u` read at the point itself, that coordinate
is at most `2 |u|` times the `p`-th power of `|v|` at the transverse center. -/
theorem transverse_fixed
    (strict : ∀ sign ν, (((H.packet f).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν)
    (p : ℕ) (u : ℝ) (w : Fin N) (center : c w = 0) (q : ℕ → Space (N + K))
    (conv : ∀ j, Tendsto (fun i => q i (Fin.castAdd K j)) atTop (𝓝 (c j)))
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (free : ∀ᶠ a in atTop, ∀ i, q a (Fin.natAdd N i) = B.point (σ a) (Fin.natAdd N i))
    (fixed : ∀ᶠ a in atTop, q a (Fin.castAdd K w) = H.value f (q a) ^ p * u) :
    ∀ᶠ a in atTop, |q a (Fin.castAdd K w)| ≤
      2 * |u| * |H.value f (transverseCenter (Fin.castAdd K w) (q a))| ^ p := by
  let ε : ℝ := 1 / (2 * (|u| + 1))
  have hε : 0 < ε := by positivity
  let ε₀ : ℝ := ε / ((p : ℝ) + 1)
  have hε₀ : 0 < ε₀ := by positivity
  have small : ε * |u| ≤ 1 / 2 := by
    show 1 / (2 * (|u| + 1)) * |u| ≤ 1 / 2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg u]
  have scaled : (p : ℝ) * ε₀ ≤ ε := by
    show (p : ℝ) * (ε / ((p : ℝ) + 1)) ≤ ε
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hε]
  let Q₁ := H.jetField f ok [Fin.castAdd K w]
  obtain ⟨cut₁, r₁, hr₁, small₁⟩ :=
    H.jets_small_on_field f ok pos strict [Fin.castAdd K w] 1 ε₀ hε₀
  let Q₀ := H.jetField f ok []
  obtain ⟨cut₀, r₀, hr₀, small₀⟩ := H.jets_small_on_field f ok pos strict [] 1 1 one_pos
  obtain ⟨s₁, hs₁, room₁⟩ := room_of_anchor_free_of_restriction B cut₁
  obtain ⟨s₀, hs₀, room₀⟩ := H.room_of_anchor_free f ok
  obtain ⟨sValue, hsValue, roomValue⟩ := room_of_anchor_free_of_restriction B cut₀
  let R := min (min r₁ r₀) (min s₁ (min s₀ sValue))
  have hR : 0 < R := lt_min (lt_min hr₁ hr₀) (lt_min hs₁ (lt_min hs₀ hsValue))
  have ord : ∀ᶠ a in atTop, ∀ j, dist (q a (Fin.castAdd K j)) (c j) < R / 2 :=
    Filter.eventually_all.mpr fun j =>
      (Metric.tendsto_nhds.mp (conv j)) (R / 2) (by positivity)
  filter_upwards [hσ.eventually small₁, hσ.eventually small₀, hσ.eventually room₁,
    hσ.eventually room₀, hσ.eventually roomValue, ord, free, fixed] with a e₁ e₀ m₁ m₀ mValue hord hfree hfix
  let z : ℝ → Space (N + K) := fun s => Function.update (q a) (Fin.castAdd K w) s
  have zord : ∀ s ∈ uIcc 0 (q a (Fin.castAdd K w)), ∀ j,
      dist (z s (Fin.castAdd K j)) (c j) < R := by
    intro s hs j
    by_cases hj : j = w
    · rw [hj]
      have hs' : |s| ≤ |q a (Fin.castAdd K w)| := by
        simpa using abs_sub_left_of_mem_uIcc hs
      have hw := hord w
      rw [center, Real.dist_eq, sub_zero] at hw
      simp only [z, Function.update_self]
      rw [center, Real.dist_eq, sub_zero]
      linarith
    · have ne : Fin.castAdd K j ≠ Fin.castAdd K w := fun h => hj (Fin.castAdd_injective _ _ h)
      simp only [z, Function.update_of_ne ne]
      linarith [hord j]
  have zfree : ∀ s, ∀ i, z s (Fin.natAdd N i) = B.point (σ a) (Fin.natAdd N i) := by
    intro s i
    have ne : Fin.natAdd N i ≠ Fin.castAdd K w := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp only [z, Function.update_of_ne ne]
    exact hfree i
  have freeLe : ∀ s, ∀ i, |z s (Fin.natAdd N i) - B.point (σ a) (Fin.natAdd N i)| ≤ 1 := by
    intro s i
    rw [zfree s i, sub_self, abs_zero]
    exact zero_le_one
  have zroom : ∀ s ∈ uIcc 0 (q a (Fin.castAdd K w)),
      z s ∈ ((H.packet f).get ok).core.realDomain := fun s hs =>
    m₀ (z s) (fun j => lt_of_lt_of_le (zord s hs j)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))) (zfree s)
  have zroomValue : ∀ s ∈ uIcc 0 (q a (Fin.castAdd K w)), z s ∈ Q₀.core.realDomain :=
    fun s hs => mValue (z s) (fun j => lt_of_lt_of_le (zord s hs j)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))) (zfree s)
  have zroom₁ : ∀ s ∈ uIcc 0 (q a (Fin.castAdd K w)),
      z s ∈ Q₁.core.realDomain := fun s hs =>
    m₁ (z s) (fun j => lt_of_lt_of_le (zord s hs j)
      (le_trans (min_le_right _ _) (min_le_left _ _))) (zfree s)
  have hasDeriv : ∀ s ∈ uIcc 0 (q a (Fin.castAdd K w)),
      HasDerivAt (fun s => H.value f (z s))
        (fderiv ℝ (H.value f) (z s) (Pi.single (Fin.castAdd K w) 1)) s := by
    intro s hs
    have hf : DifferentiableAt ℝ (H.value f) (z s) :=
      (H.analytic_on_room f ok _ (zroom s hs)).differentiableAt
    exact hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_update (q a) (Fin.castAdd K w) s)
  have dsmall : ∀ s ∈ uIcc 0 (q a (Fin.castAdd K w)),
      |fderiv ℝ (H.value f) (z s) (Pi.single (Fin.castAdd K w) 1)| ≤ ε₀ := fun s hs =>
    e₁ (z s) (zroom₁ s hs) (fun j => lt_of_lt_of_le (zord s hs j)
      (le_trans (min_le_left _ _) (min_le_left _ _))) (freeLe s)
  have vsmall : ∀ s ∈ uIcc 0 (q a (Fin.castAdd K w)), |H.value f (z s)| ≤ 1 := fun s hs =>
    e₀ (z s) (zroomValue s hs) (fun j => lt_of_lt_of_le (zord s hs j)
      (le_trans (min_le_left _ _) (min_le_right _ _))) (freeLe s)
  have key := abs_fixed_le (φ := fun s => H.value f (z s) ^ p)
    (φ' := fun s => (p : ℝ) * H.value f (z s) ^ (p - 1) *
      fderiv ℝ (H.value f) (z s) (Pi.single (Fin.castAdd K w) 1))
    (t := q a (Fin.castAdd K w)) (u := u) (ε := ε)
    (fun s hs => (hasDeriv s hs).pow p)
    (fun s hs => by
      have h1 : |H.value f (z s)| ^ (p - 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (vsmall s hs)
      calc |(p : ℝ) * H.value f (z s) ^ (p - 1) *
              fderiv ℝ (H.value f) (z s) (Pi.single (Fin.castAdd K w) 1)|
          = (p : ℝ) * |H.value f (z s)| ^ (p - 1) *
              |fderiv ℝ (H.value f) (z s) (Pi.single (Fin.castAdd K w) 1)| := by
            rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
        _ ≤ (p : ℝ) * 1 * ε₀ := by
            gcongr
            exact dsmall s hs
        _ ≤ ε := by rw [mul_one]; exact scaled)
    small
    (by simp only [z, Function.update_eq_self]; exact hfix)
  simpa only [z, transverseCenter, abs_pow] using key

end StageHistory

#print axioms abs_fixed_le
#print axioms StageHistory.room_of_anchor_free
#print axioms StageHistory.transverse_fixed

end Hilbert16.CleanRoom
