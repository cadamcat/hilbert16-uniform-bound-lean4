import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.CertifiedSourceCutRebase
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledOrdinaryFamily
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledRoomGrowth
/-! # Ordinary growth and Taylor control of selected value-offset profiles -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter Set Hilbert16.OrdinaryPacketPackages Hilbert16.CleanRoom Hilbert16.CleanRoom.RateFamilyPreparation
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {plan : ∀ Q, PlannedPacketRequest C Q} {V : PacketAvailability C plan} {rate : ℝ}
  {x : ℕ → Space n} {centers : ℕ → ℝ}

/-- The uniformly bounded offsets and the actual scalar derivative bound
give the ordinary numerical comparisons for a selected family.
Source: 03-separation.tex:91–112,1146–1166,1288–1299;
04-calculus.tex:46–77,717–729,743–785. -/
theorem SelectedHistoryFamily.profile_rateGapOrdinaryGrowth (S : SelectedHistoryFamily V rate R)
    (profile : S.ValueOffsetProfile x centers)
    {K : ℝ} (nonneg : 0 ≤ K) (offset : ∀ i, ‖x i - b‖ ≤ K) :
    RateGapOrdinaryGrowth S.family := by
  obtain ⟨φ, domains, _, _, _, values, _, _, room, _⟩ := profile
  let H : RateThreshold m := ⟨[]⟩
  refine ⟨H, fun e held => (List.not_mem_nil held).elim, ?_⟩
  refine OrdinaryRoomGrowth.of_profiled S.family.test H S.family.bufferBound S.family.buffer_bound
    (fun q => (φ q).value) x K nonneg offset (fun q z => funext (values q z))
    (fun q sign j z hz => ((φ q).holomorphic z (domains q sign j hz)).differentiableAt) ?_
  obtain ⟨D, bound⟩ := room.2
  exact ⟨D, fun i sign j z hz => bound i sign j z hz ((S.family.test i).cut_le_re_of_mem_room hz)⟩

/-- The scalar forward Taylor estimates transfer to the vector profile
on its selected rooms. The controlled family supplies the real bounds
and small jets through its already planned real jet order.
Source: 03-separation.tex:91–112,1146–1166,1288–1299;
04-calculus.tex:46–77,717–729,743–785. -/
theorem SelectedHistoryFamily.profile_ordinaryTaylor (S : SelectedHistoryFamily V rate R)
    (profile : S.ValueOffsetProfile x centers)
    {K : ℝ} (nonneg : 0 ≤ K) (offset : ∀ i, ‖x i - b‖ ≤ K)
    {M : ℕ} (order : M ≤ R.jetOrder) :
    Nonempty (OrdinaryTaylorControl S.family M) := by
  obtain ⟨φ, domains, _, _, _, values, _, real, _, _⟩ := profile
  let control := (real M).some
  let B := S.family.commonBound + K * control.constant
  have enlarge : S.family.commonBound ≤ B := le_add_of_nonneg_right (mul_nonneg nonneg control.constant_positive.le)
  refine ⟨⟨B, S.family.commonBound_positive.trans_le enlarge, S.family.smallJets, ?_, ?_, ?_⟩⟩
  · intro i j a le u inside after
    exact (S.family.ordinary_jet_bound i j a (le.trans order) u inside after).trans enlarge
  · intro L i j a pos le u inside after near
    exact S.family.positive_jet_small L i j a pos (le.trans order) u inside after near
  · intro i sign j a u v inside after
    let c : ℂ := b a
    let d : ℂ := (x i a : ℂ) - b a
    let ref := fun w : ℝ => ((φ i).real_reference w 0 : ℂ)
    have past : (S.family.test i).workingAnchor - R.backstep < u := by
      simpa using (S.family.test i).cut_lt_re_of_mem_room inside
    have references :
        (fun w : ℝ => ((S.family.test i).ordinary.real_reference w a : ℂ)) =ᶠ[𝓝 u]
          fun w => c + d • ref w := by
      filter_upwards [Ioi_mem_nhds past] with w later
      have root := (S.family.test i).root_ray_of_cut_lt C.firstBand C.firstBand_zero true later
      have ordinary := ((S.family.test i).room_ordinary_range root).1
      change ((S.family.test i).ordinary.real_reference w a : ℂ) =
        (b a : ℂ) + ((x i a : ℂ) - (b a : ℂ)) • ((φ i).real_reference w 0 : ℂ)
      rw [← congrFun ((S.family.test i).ordinary.real_agreement w ordinary) a,
        ← congrFun ((φ i).real_agreement w (domains i true C.firstBand root)) 0, values i (w : ℂ) a,
        smul_eq_mul, mul_comm ((φ i).value (w : ℂ) 0)]
    have sameTaylor :
        realTaylor M (fun w => ((S.family.test i).ordinary.real_reference w a : ℂ)) u v =
          realTaylor M (fun w => c + d • ref w) u v := by
      unfold realTaylor
      exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (realJet_congr_nhds references j)
    have size : ‖d‖ ≤ K := by
      change ‖((x i a : ℂ) - b a)‖ ≤ K
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact (norm_le_pi_norm (x i - b) a).trans (offset i)
    rw [sameTaylor, profiled_realTaylor_affine, values i _ a]
    change ‖c + (φ i).value ((u : ℂ) + Complex.I * v) 0 * d -
        (c + d • realTaylor M ref u v)‖ ≤ _
    rw [show c + (φ i).value ((u : ℂ) + Complex.I * v) 0 * d - (c + d • realTaylor M ref u v) =
        d * ((φ i).value ((u : ℂ) + Complex.I * v) 0 - realTaylor M ref u v) by
      rw [smul_eq_mul]
      ring, norm_mul]
    calc
      _ ≤ K * (control.constant * |v| ^ (M + 1)) :=
        mul_le_mul size (control.comparison i u v (domains i sign j inside) after) (norm_nonneg _) nonneg
      _ ≤ B * |v| ^ (M + 1) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left S.family.commonBound_positive.le)
          (pow_nonneg (abs_nonneg v) _)

#print axioms SelectedHistoryFamily.profile_rateGapOrdinaryGrowth
#print axioms SelectedHistoryFamily.profile_ordinaryTaylor

end Hilbert16.Blueprint
