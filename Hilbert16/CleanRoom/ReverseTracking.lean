import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReverseNear
import Hilbert16.CleanRoom.ReverseNearIn
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.TaylorDerivatives
import Hilbert16.EliminationCharts.TaylorErrors
/-! # Reverse Taylor comparison at transported points

At points tracking the original anchors the free displacement remains
bounded on the cut balls. The independent reverse Taylor bound thus
applies about the actual transported points, using the transverse
coordinate there and allowing a fixed power loss in its size.
Source: `05-elimination.tex:264–281,307–332,452–474,495–506`. -/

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

/-- A bound on the m-th power of the transverse displacement at the
center costs a factor m in the Taylor depth. -/
theorem reverse_tracking (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive) (w : Fin N) (center : c w = 0)
    (J order requested m : ℕ) (hm : 1 ≤ m)
    (depth : order < J) (accuracy : m * requested + order ≤ J)
    {t : ℕ → Space (N + K)} {s : ℕ → ℕ} (h : Tracks B.point c t s)
    {ρ : ℕ → ℝ} {power : ℕ} (hpower : 1 ≤ power) (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) (slice : ℕ → Set (Space (N + K)))
    (room : RoomIn t ρ power slice ((H.packet f).get ok).core.realDomain)
    (transverse : ∃ C : ℝ, ∀ᶠ a in atTop, |t a (Fin.castAdd K w)| ^ m ≤ C * ρ a) :
    NearIn t ρ power slice order requested
      (fun _ => H.value (f.reverseTaylor w J))
      (fun _ z => H.value f (transverseCenter (Fin.castAdd K w) z)) := by
  obtain ⟨r, D, hr, hD, near⟩ :=
    H.reverse_near f ok pos w center J order (m * requested) depth accuracy 2
  obtain ⟨c₀, hc₀, hroom⟩ := room
  obtain ⟨C, hC⟩ := transverse
  let R := (H.packet f).get ok
  obtain ⟨r₂, hr₂, sub⟩ := Metric.isOpen_iff.mp R.core.ordinaryDomain_open c R.core.ordinary_contains
  have hr₀ := lt_min hr hr₂
  let c' := min c₀ 1
  have hc' : 0 < c' := lt_min hc₀ one_pos
  refine ⟨c', D * ((2 : ℝ) ^ m * (|C| + 1)) ^ requested, hc', by positivity, ?_⟩
  have rad : Tendsto (fun a => c' * ρ a ^ power) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : power ≠ 0), mul_zero] using (lim.pow power).const_mul c'
  filter_upwards [h.1.eventually near, h.near hr₀, hroom, hC, unit,
    rad.eventually (gt_mem_nhds (half_pos hr₀))] with a ha hn hroom' hCa hu hr' x hx
  have inRoom : x ∈ R.core.realDomain := hroom'
    (mem_region_of_le (pow_nonneg hu.1.le _) (min_le_left _ _) hx)
  have hd : dist x (t a) < c' * ρ a ^ power := hx.1
  have hdρ : dist x (t a) ≤ ρ a :=
    hd.le.trans ((mul_le_of_le_one_left (pow_nonneg hu.1.le _) (min_le_right _ _)).trans
      (pow_le_of_le_one hu.1.le hu.2 (by omega)))
  obtain ⟨ord, fr⟩ := hn x (hd.trans hr')
  have bound : |x (Fin.castAdd K w)| ^ m ≤ 2 ^ m * (|C| + 1) * ρ a := by
    let j := Fin.castAdd K w
    have d := (dist_le_pi_dist x (t a) j).trans hdρ
    rw [Real.dist_eq] at d
    have le : |x j| ≤ 2 * max (ρ a) |t a j| := by
      have h := abs_add_le (x j - t a j) (t a j)
      rw [sub_add_cancel] at h
      linarith [le_max_left (ρ a) |t a j|, le_max_right (ρ a) |t a j|]
    have ma : max (ρ a) |t a j| ^ m ≤ (|C| + 1) * ρ a := by
      rcases le_total (ρ a) |t a j| with e | e
      · rw [max_eq_right e]
        exact hCa.trans (mul_le_mul_of_nonneg_right
          ((le_abs_self C).trans (le_add_of_nonneg_right one_pos.le)) hu.1.le)
      · rw [max_eq_left e]
        exact (pow_le_of_le_one hu.1.le hu.2 (by omega : m ≠ 0)).trans
          (le_mul_of_one_le_left hu.1.le (by simp))
    exact (pow_le_pow_left₀ (abs_nonneg _) le m).trans (by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left ma (by positivity))
  have centered : transverseCenter (Fin.castAdd K w) x ∈ R.core.realDomain := by
    refine (R.core.real_domain_product _).mpr ⟨sub ?_, ?_⟩
    · rw [mem_ball, dist_pi_lt_iff hr₂]
      intro j
      by_cases hj : j = w
      · subst j
        simpa only [transverseCenter, Function.update_self, center, dist_self] using hr₂
      · have ne : Fin.castAdd K j ≠ Fin.castAdd K w := fun e => hj (Fin.castAdd_injective _ _ e)
        simp only [transverseCenter, Function.update_of_ne ne]
        exact (ord j).trans_le (min_le_right _ _)
    · have eq : (fun i => transverseCenter (Fin.castAdd K w) x (Fin.natAdd N i)) =
          fun i => x (Fin.natAdd N i) := by
        funext i
        have ne : Fin.natAdd N i ≠ Fin.castAdd K w := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        exact Function.update_of_ne ne _ _
      rw [eq]
      exact ((R.core.real_domain_product _).mp inRoom).2
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [H.reverse_value]
    exact (analyticAt_reverseTaylor (H.analytic_on_room f ok x inRoom) (Fin.castAdd K w) J).contDiffAt
  · exact (analyticAt_transverseCenter (Fin.castAdd K w)
      (H.analytic_on_room f ok _ centered)).contDiffAt
  · have step := ha x inRoom (fun j => (ord j).trans_le (min_le_left _ _))
      (fun i => (fr i).trans (by linarith [hu.2])) j hj
    rw [pow_mul] at step
    refine step.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) bound requested) hD.le).trans ?_)
    rw [mul_pow, mul_assoc]

#print axioms reverse_tracking

end Hilbert16.CleanRoom.StageHistory
