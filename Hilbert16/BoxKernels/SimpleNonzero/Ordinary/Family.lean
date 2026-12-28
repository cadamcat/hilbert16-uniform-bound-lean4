import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Pending.ZoneMem
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Room
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Small
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Family
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.TerminalModels.StableCoordinates
/-!
# Finite families of ordinary rooms

For a root branch with small form, the parameter tuples of the bounded-ratio
passages lie in a compact zone of small amplitudes. Finitely many centers of
the zone carry ordinary rooms with lengths up to a given bound; in each room
the compact box of admitted actual arguments is covered by finitely many balls
whose doubles lie in the room.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The size premise of the ordinary letters of a branch. -/
def OrdSize (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) : Prop :=
  600 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) *
    (1 + Fm.remA.bound / Fm.radius) ≤ min 1 Fm.radius

/-- The common parameter slack of the ordinary rooms of a branch. -/
def ordSlack (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) : ℝ :=
  min (stParamR Fm hlam / 2) (Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)))

theorem ordSlack_pos (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) :
    0 < ordSlack Fm hlam :=
  lt_min (by linarith [stParamR_pos Fm hlam]) (mul_pos Fm.size_positive (Real.exp_pos _))

/-- The compact zone of small-amplitude parameter tuples of a branch. -/
def ordZone (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) :
    Set (Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ) :=
  closure (physOrdA Fm) ×ˢ (closedBall 0 (Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)))
    ×ˢ (Icc (-(1 / 32)) (1 / 32) ×ˢ Icc 0 3))

theorem ordZone_compact (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) :
    IsCompact (ordZone Fm hlam) :=
  (physOrdA_closure_compact Fm).prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod isCompact_Icc))

section Bounds

variable (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (hs : OrdSize Fm hlam)
include hs

theorem OrdSize.exp_le : Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) ≤
    Fm.radius / 600 := by
  have hR := Fm.radius_positive
  have hb := Fm.remA.bound_positive
  have h1 : 1 ≤ 1 + Fm.remA.bound / Fm.radius := by
    have : 0 ≤ Fm.remA.bound / Fm.radius := by positivity
    linarith
  have h0 : 0 ≤ Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) :=
    (mul_pos Fm.size_positive (Real.exp_pos _)).le
  have : 600 * (Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam))) ≤ Fm.radius := by
    calc 600 * (Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)))
        ≤ 600 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) *
          (1 + Fm.remA.bound / Fm.radius) := by nlinarith
      _ ≤ min 1 Fm.radius := hs
      _ ≤ Fm.radius := min_le_right _ _
  linarith

theorem OrdSize.exp_le' : Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) *
    Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ Fm.radius / 600 := by
  have h := OrdSize.exp_le Fm hlam hs
  have e : Real.exp (2 * addExpSum (nonzeroSlow N hlam)) =
      Real.exp (addExpSum (nonzeroSlow N hlam)) * Real.exp (addExpSum (nonzeroSlow N hlam)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e] at h; linarith

theorem OrdSize.size_le : Fm.size ≤ 1 / 600 := by
  have hb := Fm.remA.bound_positive
  have hR := Fm.radius_positive
  have hE : 1 ≤ Real.exp (2 * addExpSum (nonzeroSlow N hlam)) :=
    Real.one_le_exp (by have := addExpSum_nonneg (nonzeroSlow N hlam); linarith)
  have h1 : 1 ≤ 1 + Fm.remA.bound / Fm.radius := by
    have : 0 ≤ Fm.remA.bound / Fm.radius := by positivity
    linarith
  have hsz := Fm.size_positive
  have : 600 * Fm.size ≤ 1 := by
    calc 600 * Fm.size ≤ 600 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) *
          (1 + Fm.remA.bound / Fm.radius) := by
          have : 600 * Fm.size ≤ 600 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) := by
            nlinarith
          nlinarith
      _ ≤ min 1 Fm.radius := hs
      _ ≤ 1 := min_le_left _ _
  linarith

end Bounds

/-- The center of a tuple of the ordinary zone. -/
def ordCenterOf (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (hs : OrdSize Fm hlam)
    (z : Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ)
    (hz : z ∈ ordZone Fm hlam) : StCenter Fm hlam where
  ω0 := z.1
  χ0 := z.2.1
  δ0 := z.2.2.1
  M0 := z.2.2.2
  hω0 := by
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hz.1 (Fm.radius / 2)
      (by linarith [Fm.radius_positive])
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by rw [← dist_eq_norm]; exact hdist⟩
  hχ0 := by
    have h := mem_closedBall_zero_iff.mp hz.2.1
    have hE := Real.exp_pos (addExpSum (nonzeroSlow N hlam))
    have h' := OrdSize.exp_le' Fm hlam hs
    calc ‖z.2.1‖ * Real.exp (addExpSum (nonzeroSlow N hlam))
        ≤ Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) *
          Real.exp (addExpSum (nonzeroSlow N hlam)) := mul_le_mul_of_nonneg_right h hE.le
      _ ≤ Fm.radius / 4 := by linarith [Fm.radius_positive]
  hδ0 := abs_le.mpr hz.2.2.1
  hM0 := hz.2.2.2

theorem ordCenterOf_pt (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (hs : OrdSize Fm hlam)
    (z : Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ)
    (hz : z ∈ ordZone Fm hlam) : (ordCenterOf Fm hlam hs z hz).pt = stPar z := rfl

theorem ordCenterOf_chi (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (hs : OrdSize Fm hlam)
    (z : Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ)
    (hz : z ∈ ordZone Fm hlam) :
    ‖(ordCenterOf Fm hlam hs z hz).χ0‖ ≤ Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) :=
  mem_closedBall_zero_iff.mp hz.2.1

/-- The ordinary room of a center of the zone, with lengths below `S_max`. -/
def ordRoomOf (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (hs : OrdSize Fm hlam)
    (rev : Bool) (Smax : ℝ) (C : StCenter Fm hlam)
    (hC : ‖C.χ0‖ ≤ Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam))) :
    OrdRoom Fm hlam rev C where
  Smax := Smax
  amp := 2 * Fm.size
  slack := ordSlack Fm hlam
  amp_pos := by linarith [Fm.size_positive]
  slack_pos := ordSlack_pos Fm hlam
  slack_le := min_le_left _ _
  chi_small := by
    have hE := Real.exp_pos (addExpSum (nonzeroSlow N hlam))
    have h1 : ordSlack Fm hlam ≤ Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) :=
      min_le_right _ _
    have h' := OrdSize.exp_le' Fm hlam hs
    calc (‖C.χ0‖ + ordSlack Fm hlam) * Real.exp (addExpSum (nonzeroSlow N hlam))
        ≤ (2 * (Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)))) *
          Real.exp (addExpSum (nonzeroSlow N hlam)) := by gcongr; linarith
      _ ≤ Fm.radius / 2 := by linarith [Fm.radius_positive]
  small := by
    have hE := Real.exp_pos (addExpSum (nonzeroSlow N hlam))
    have h1 : ordSlack Fm hlam ≤ Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) :=
      min_le_right _ _
    have hR := Fm.radius_positive
    have hb := Fm.remA.bound_positive
    have hsz := Fm.size_positive
    have hχ : (‖C.χ0‖ + ordSlack Fm hlam) * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤
        2 * (Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam))) := by
      have e : Real.exp (2 * addExpSum (nonzeroSlow N hlam)) =
          Real.exp (addExpSum (nonzeroSlow N hlam)) * Real.exp (addExpSum (nonzeroSlow N hlam)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      calc (‖C.χ0‖ + ordSlack Fm hlam) * Real.exp (addExpSum (nonzeroSlow N hlam))
          ≤ (2 * (Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)))) *
            Real.exp (addExpSum (nonzeroSlow N hlam)) := by gcongr; linarith
        _ = _ := by ring
    have hG : ordG Fm hlam C (ordSlack Fm hlam) ≤
        64 * Fm.remA.bound * (Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam))) /
          Fm.radius := by
      unfold ordG
      rw [div_le_div_iff_of_pos_right hR]
      nlinarith
    have hE2 : 1 ≤ Real.exp (2 * addExpSum (nonzeroSlow N hlam)) :=
      Real.one_le_exp (by have := addExpSum_nonneg (nonzeroSlow N hlam); linarith)
    set e := Real.exp (2 * addExpSum (nonzeroSlow N hlam)) with he
    have hmain : 600 * Fm.size * e * (1 + Fm.remA.bound / Fm.radius) ≤ Fm.radius :=
      hs.trans (min_le_right _ _)
    have hbR : Fm.remA.bound / Fm.radius * Fm.radius = Fm.remA.bound := by field_simp
    have hk : 64 * Fm.remA.bound * (Fm.size * e) / Fm.radius =
        64 * (Fm.size * e) * (Fm.remA.bound / Fm.radius) := by ring
    rw [hk] at hG
    have hpos : 0 ≤ Fm.remA.bound / Fm.radius := by positivity
    nlinarith

/-- A finite family of ordinary rooms of a branch for one orientation, with
kernel balls covering the admitted actual arguments with lengths in `[0, S₀]`. -/
structure OrdFamily (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (rev : Bool)
    (S₀ : ℝ) where
  count : ℕ
  C : Fin count → StCenter Fm hlam
  M : ∀ q, OrdRoom Fm hlam rev (C q)
  nb : Fin count → ℕ
  c : ∀ q, Fin (nb q) → Space (StDim N + 1 + 1)
  ρ : ∀ q, Fin (nb q) → ℝ
  hρ : ∀ q b, 0 < ρ q b
  hball : ∀ q b, ball (c q b) (2 * ρ q b) ⊆ (M q).domain
  cover_zone : ∀ z ∈ ordZone Fm hlam, ∃ q, ‖stPar z - (C q).pt‖ < ordSlack Fm hlam / 2
  cover_box : ∀ q, ∀ Sq ∈ Icc (0 : ℝ) S₀, ∀ v : ℝ, |v| ≤ Fm.size → ∀ η : Space (StDim N),
    ‖η - (C q).pt‖ ≤ ordSlack Fm hlam / 2 → ∃ b, stPoint Sq v η ∈ ball (c q b) (ρ q b)

theorem exists_ordFamily (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (hs : OrdSize Fm hlam) (rev : Bool) (S₀ : ℝ) : Nonempty (OrdFamily Fm hlam rev S₀) := by
  classical
  have hsl := ordSlack_pos Fm hlam
  set U : ∀ z ∈ ordZone Fm hlam,
      Set (Space N.factor.ordinaryCount × Space (N.profiles.count + 1) × ℝ × ℝ) :=
    fun z _ => stPar ⁻¹' ball (stPar z) (ordSlack Fm hlam / 2) with hU
  have hUn : ∀ z (hz : z ∈ ordZone Fm hlam), U z hz ∈ 𝓝 z := fun z hz =>
    stPar_continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by linarith))
  obtain ⟨t, ht⟩ := (ordZone_compact Fm hlam).elim_nhds_subcover' U hUn
  set e := t.equivFin
  set Cq : Fin t.card → StCenter Fm hlam := fun q =>
    ordCenterOf Fm hlam hs _ (e.symm q).1.2 with hCq
  set Mq : ∀ q, OrdRoom Fm hlam rev (Cq q) := fun q =>
    ordRoomOf Fm hlam hs rev (S₀ + 1) (Cq q) (ordCenterOf_chi Fm hlam hs _ (e.symm q).1.2)
    with hMq
  -- the compact boxes of admitted actual arguments
  set K : Fin t.card → Set (Space (StDim N + 1 + 1)) := fun q =>
    (fun w : ℝ × ℝ × Space (StDim N) => stPoint w.1 w.2.1 w.2.2) ''
      (Icc 0 S₀ ×ˢ (Icc (-Fm.size) Fm.size ×ˢ closedBall (Cq q).pt (ordSlack Fm hlam / 2)))
    with hK
  have hKc : ∀ q, IsCompact (K q) := by
    intro q
    refine (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).image ?_
    exact (stableLayout (StDim N)).symm.continuous
  have hKd : ∀ q, K q ⊆ (Mq q).domain := by
    intro q x hx
    obtain ⟨⟨Sq, v, η⟩, ⟨hS, hv, hη⟩, rfl⟩ := hx
    show -(1 / 2) < (stableLayout (StDim N) (stPoint Sq v η)).1 ∧ _
    rw [stPoint_layout]
    refine ⟨by linarith [hS.1], ?_, ?_, ?_⟩
    · show Sq < S₀ + 1; linarith [hS.2]
    · show |v| < 2 * Fm.size
      have := abs_le.mpr hv
      linarith [Fm.size_positive]
    · show ‖η - (Cq q).pt‖ < ordSlack Fm hlam
      have := mem_closedBall_iff_norm.mp hη
      linarith
  choose nb c ρ hρ hball hcov using fun q => exists_dom_ball_cover (hKc q) (Mq q).domain_open (hKd q)
  refine ⟨{
    count := t.card
    C := Cq
    M := Mq
    nb := nb
    c := c
    ρ := ρ
    hρ := hρ
    hball := hball
    cover_zone := fun z hz => ?_
    cover_box := fun q Sq hS v hv η hη => hcov q _ ⟨(Sq, v, η), ⟨hS, abs_le.mp hv,
      mem_closedBall_iff_norm.mpr hη⟩, rfl⟩ }⟩
  obtain ⟨y, hyt, hcy⟩ := mem_iUnion₂.mp (ht hz)
  refine ⟨e ⟨y, hyt⟩, ?_⟩
  have hpt : (Cq (e ⟨y, hyt⟩)).pt = stPar y := by
    show stPar (e.symm (e ⟨y, hyt⟩)).1.1 = stPar y
    rw [Equiv.symm_apply_apply]
  rw [hpt]
  simpa [hU, mem_ball, dist_eq_norm] using hcy

end Hilbert16.BoxKernels
