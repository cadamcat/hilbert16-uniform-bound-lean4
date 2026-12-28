import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AdjacentJoinProxies
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralLogGlue
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstProxyGeometry
import Hilbert16.RootTargets.RootGeometry
/-!
# Inner proxies for the original first-child coupling

The glued central logarithms are holomorphic on the full root proxy
domain. Their exponentials agree exactly with the root scales, and
compare with the first entering scales by the original adjacent join.
One exponential error modulus and one finite threshold serve all members.
Source: 03-separation.tex:270–294,321–331,379–433,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The actual original first-child coupling has inner proxies, constructed
from its existing central determinations and bounds, without a proxy premise. -/
theorem probe_first_inner_proxies (G : CoupledFamily A E p ell) (hp : p.val = 1)
    (far : CoupledFarThreshold G) :
    ∃ I : CoupledInnerProxies G,
      I.offset = 0 ∧ I.error.value = (fun u => Real.exp (-u)) ∧
      (∀ i l, I.logarithm i l = probeCentralLogarithm (E i) l) ∧
      ∀ i l, I.scale i l = (fun z => Complex.exp (probeCentralLogarithm (E i) l z)) := by
  obtain ⟨H, hH, hjoin⟩ := probe_adjacent_join_decay G.bounds.toUniformPacketBounds 1 zero_lt_one
  let far' : CoupledFarThreshold G := {
    threshold := ⟨far.threshold.comparisons ++ H.comparisons⟩
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact far.expressions e he
      · exact hH e he
    packet_ready := by
      intro i u hu
      exact far.packet_ready i u (fun e he => hu e (List.mem_append_left _ he)) }
  let error : VanishingModulus := {
    value := fun u => Real.exp (-u)
    nonnegative := fun u => (Real.exp_pos _).le
    tends_zero := Real.tendsto_exp_neg_atTop_nhds_zero }
  have hroot : ∀ q : Fin m, q < p → q = C.firstBand := by
    intro q hq
    apply Fin.ext
    have hr := C.firstBand_zero
    change q.val < p.val at hq
    omega
  have hpnext : C.firstBand.val + 1 < m := by
    have hr := C.firstBand_zero
    have hpm := p.isLt
    omega
  have hnext : (⟨C.firstBand.val + 1, hpnext⟩ : Fin m) = p := by
    apply Fin.ext
    change C.firstBand.val + 1 = p.val
    rw [C.firstBand_zero, hp]
  let I : CoupledInnerProxies G := {
    far := far'
    offset := 0
    offset_nonnegative := le_rfl
    position := 0
    error := error
    scale := fun i l z => Complex.exp (probeCentralLogarithm (E i) l z)
    logarithm := fun i l => probeCentralLogarithm (E i) l
    scale_holomorphic := by
      intro i q l hq _ z hz
      have heq := hroot q hq
      subst q
      exact ((probeCentralLogarithm_analyticAt (E i) l hz.1).cexp').differentiableAt.differentiableWithinAt
    logarithm_holomorphic := by
      intro i q hq z hz
      have heq := hroot q hq
      subst q
      exact (probeCentralLogarithm_analyticAt (E i) C.firstBand hz.1).differentiableAt.differentiableWithinAt
    lifted_identity := fun _ _ _ _ _ _ => rfl
    scale_approximation := by
      intro i q l sign j z hq _ hj hz hnonneg hupper hjroom _ hready
      have heq := hroot q hq
      subst q
      have hroom := probe_root_proxy_room (A.test i).geometry C.firstBand C.firstBand_zero sign hz hnonneg
      change ‖Complex.exp (probeCentralLogarithm (E i) l z) -
        ((A.test i).geometry.determination sign j).scale l z‖ ≤ Real.exp (-z.re)
      rw [probeCentralLogarithm_eq (E i) l sign hroom]
      by_cases hjroot : j = C.firstBand
      · subst j
        simp only [BandDetermination.scale, sub_self, norm_zero]
        exact (Real.exp_pos _).le
      · have hjp : j = p := by
          apply Fin.ext
          have hr := C.firstBand_zero
          have hne : j.val ≠ C.firstBand.val := fun h => hjroot (Fin.ext h)
          change j.val = p.val
          omega
        subst j
        have hcollar := probe_first_proxy_collar (A.test i).geometry
          C.firstBand p C.firstBand_zero hp sign hz hnonneg hupper hjroom
        have hpl : C.firstBand ≤ l := by change C.firstBand.val ≤ l.val; rw [C.firstBand_zero]; omega
        have h := (hjoin i sign C.firstBand hpnext l z hpl hcollar
          (fun e he => hready e (List.mem_append_right _ he))).2
        rw [hnext] at h
        simpa only [one_mul, BandDetermination.scale] using h
    logarithm_approximation := by
      intro i q sign j z hq hj hz hnonneg _ _ _ _
      have heq := hroot q hq
      subst q
      have hjroot : j = C.firstBand := Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj
      subst j
      have hroom := probe_root_proxy_room (A.test i).geometry C.firstBand C.firstBand_zero sign hz hnonneg
      change ‖probeCentralLogarithm (E i) C.firstBand z -
        ((A.test i).geometry.determination sign C.firstBand).logarithm C.firstBand z‖ ≤ Real.exp (-z.re)
      rw [probeCentralLogarithm_eq (E i) C.firstBand sign hroom, sub_self, norm_zero]
      exact (Real.exp_pos _).le }
  exact ⟨I, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
