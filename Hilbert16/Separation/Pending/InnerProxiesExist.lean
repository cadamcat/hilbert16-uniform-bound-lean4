import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.InnerApproximations
import Hilbert16.Separation.Pending.InnerCorrections
import Hilbert16.Separation.Pending.InnerCoverage
import Hilbert16.Separation.RootNarrowing
/-!
# Holomorphic inner proxies of a coupling

At every inner level `q < p`, the corrected level-`l` gluings (`l = q, q + 1`)
and the logarithm of the corrected level-`q` scale are the inner proxies.
One function serves the index `l` at the levels `l − 1` and `l`.
Source: 03-separation.tex:321–433 (412), 450–472.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A new coupling at positive depth has holomorphic inner proxies: the
corrected level-`l` gluings on one cut per member past a common offset, and
the logarithm of the corrected level-`q` scale. The cut of each member lies past its start, past one far
position and past the clock positions of the far threshold; the offset is zero. -/
theorem exists_coupled_inner_proxies (G : CoupledFamily A E p ell) (I : InnerProxyInputs G)
    (hp : 0 < p.val) : Nonempty (CoupledInnerProxies G) := by
  obtain ⟨corrFar, scaleError, logError, cutFloor, hcorrBase, hcorr⟩ := exists_inner_corrections G I
  obtain ⟨apxFar, apxError, _, hapxScale, hapxLog⟩ := exists_inner_glue_approximation G I
  obtain ⟨far, hfarBase, hfloor⟩ := exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold corrFar apxFar) (cutFloor + 1)
  have hcorrReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      corrFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hfarBase i u h)).1
  have hapxReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      apxFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hfarBase i u h)).2
  obtain ⟨T, hT⟩ := I.forward_ready hp far.threshold far.expressions
  -- each member is cut past its start, past one far position and past the clock positions of `far`
  let ub : ι → ℝ := fun i =>
    clockReach (A.test i).path far.threshold (max ((A.test i).workingAnchor - R.backstep) T)
  have hbase (i : ι) : max ((A.test i).workingAnchor - R.backstep) T ≤ ub i :=
    base_le_clockReach _ _ _
  have hanchor (i : ι) : (A.test i).workingAnchor - R.backstep ≤ ub i :=
    (le_max_left _ _).trans (hbase i)
  have hfarReady (i : ι) : ∀ u, ub i ≤ u → far.threshold.Ready (A.test i).path u := by
    intro u hu
    refine hT i u ?_ ((le_max_right _ _).trans ((hbase i).trans hu))
      (fun e he hc => (clock_le_clockReach _ he hc).trans hu)
    rw [(A.test i).geometry_backstep]
    exact (hanchor i).trans hu
  have hcut (i : ι) : cutFloor ≤ ub i := by
    have hstart : (A.test i).path.start ≤ ub i := by
      have h := (A.test i).geometry.path_start
      rw [(A.test i).geometry_backstep] at h
      exact h.trans (hanchor i)
    linarith [hfloor i (ub i) hstart (hfarReady i (ub i) le_rfl)]
  have hcutReady (i : ι) : ∀ u, ub i ≤ u → corrFar.threshold.Ready (A.test i).path u :=
    fun u hu => hcorrReady (hfarReady i u hu)
  have hub (i : ι) (z : ℂ) (hz : (A.test i).workingAnchor - R.backstep + 0 < z.re ∧ T < z.re ∧
      ∀ e ∈ far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 < z.re) : ub i < z.re :=
    clockReach_lt (max_lt (by linarith [hz.1]) hz.2.1) hz.2.2
  let S : ι → Fin m → ℂ → ℂ := fun i l =>
    if hl : l ≤ p then innerProxyScale G i l l hl (ub i) else fun _ => 0
  let L : ι → Fin m → ℂ → ℂ := fun i q =>
    if hq : q ≤ p then innerProxyLog G i q hq (ub i) else fun _ => 0
  have hS (i : ι) (l : Fin m) (hl : l ≤ p) : S i l = innerProxyScale G i l l hl (ub i) :=
    dif_pos hl
  have hL (i : ι) (q : Fin m) (hq : q ≤ p) : L i q = innerProxyLog G i q hq (ub i) :=
    dif_pos hq
  have hlevel {q l : Fin m} (hqp : q < p) (hl : l = q ∨ l.val = q.val + 1) :
      q ≤ l ∧ l.val ≤ q.val + 1 ∧ l ≤ p := by
    rcases hl with rfl | hl
    · exact ⟨le_rfl, Nat.le_succ _, hqp.le⟩
    · refine ⟨?_, hl.le, ?_⟩
      · change q.val ≤ l.val; omega
      · change l.val ≤ p.val; change q.val < p.val at hqp; omega
  let error : VanishingModulus :=
    { value := fun u => scaleError.value u + logError.value u + apxError.value u
      nonnegative := fun u => add_nonneg (add_nonneg (scaleError.nonnegative u)
        (logError.nonnegative u)) (apxError.nonnegative u)
      tends_zero := by
        simpa only [add_zero] using
          (scaleError.tends_zero.add logError.tends_zero).add apxError.tends_zero }
  refine ⟨{
    far := far
    offset := 0
    offset_nonnegative := le_rfl
    position := T
    error := error
    scale := S
    logarithm := L
    scale_holomorphic := ?_
    logarithm_holomorphic := ?_
    lifted_identity := ?_
    scale_approximation := ?_
    logarithm_approximation := ?_ }⟩
  · intro i q l hqp hl
    obtain ⟨hql, hlq, hlp⟩ := hlevel hqp hl
    rw [hS i l hlp]
    exact (((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) l hlp).1 l le_rfl).1.differentiableOn).mono
      (fun z hz => ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q l hql hlq hz.1,
        hub i z hz.2⟩)
  · intro i q hqp
    rw [hL i q hqp.le]
    exact ((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.1.differentiableOn).mono
      (fun z hz => ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl
        (Nat.le_succ _) hz.1, hub i z hz.2⟩)
  · intro i q z hqp hz hre
    rw [hL i q hqp.le, hS i q hqp.le]
    exact (hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.2.1 z
      ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl (Nat.le_succ _) hz,
        hub i z hre⟩
  · intro i q l sign j z hqp hl hjq hz hh0 hhq hband hhj hready
    obtain ⟨hql, hlq, hlp⟩ := hlevel hqp hl
    rw [hS i l hlp]
    have hcorrection := ((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) l hlp).1 l le_rfl).2 z
      (innerProxyDomain_subset_rootClipped (A.test i).geometry q l hql hlq hz) (hcorrReady hready)
    have hglue := hapxScale i q l hlp sign j z hqp hql hlq hjq hz hh0 hhq hband hhj
      (hapxReady hready)
    calc
      _ ≤ ‖innerProxyScale G i l l hlp (ub i) z - innerFullScale G i l l hlp z‖ +
          ‖innerFullScale G i l l hlp z - ((A.test i).geometry.determination sign j).scale l z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ scaleError.value z.re + apxError.value z.re := add_le_add hcorrection hglue
      _ ≤ error.value z.re := by
        change _ ≤ scaleError.value z.re + logError.value z.re + apxError.value z.re
        linarith [logError.nonnegative z.re]
  · intro i q sign j z hqp hjq hz hh0 hhq hband hhj hready
    rw [hL i q hqp.le]
    have hcorrection := (hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.2.2 z
      (innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl (Nat.le_succ _) hz)
      (hcorrReady hready)
    have hglue := hapxLog i q hqp.le sign j z hqp hjq hz hh0 hhq hband hhj (hapxReady hready)
    calc
      _ ≤ ‖innerProxyLog G i q hqp.le (ub i) z - innerFullLog G i q q hqp.le z‖ +
          ‖innerFullLog G i q q hqp.le z -
            ((A.test i).geometry.determination sign j).logarithm q z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ logError.value z.re + apxError.value z.re := add_le_add hcorrection hglue
      _ ≤ error.value z.re := by
        change _ ≤ scaleError.value z.re + logError.value z.re + apxError.value z.re
        linarith [scaleError.nonnegative z.re]

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_coupled_inner_proxies
