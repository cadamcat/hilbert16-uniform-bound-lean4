import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BarrierAdmission
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.CoupledGraphs
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.ProxyCutFrontier
import Hilbert16.Separation.ProxyGrowth
import Hilbert16.Separation.SourceGeometry
import Hilbert16.Separation.WeightedFrontier
/-!
# Clean cut frontiers past one common point and the narrowing start

`eventually_proxy_cut_frontier_clean` with its eventual start split into a part common to the family
(the members' geometry errors and the proxy error have common moduli) and the member's narrowing start.
Source: 03-separation.tex:43–53,321–433,825–848,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem proxy_closure_below_both_outer_sides (B : CoupledProxyFamily G) (i : ι)
    {z : ℂ} (hz : z ∈ closure (B.domain i))
    (hstart : (B.narrowing i).geometry.commonStart < z.re) :
    ∀ sign, signedHeight sign z ≤
      ((B.narrowing i).geometry.room sign p).side z.re := by
  let Q := (B.narrowing i).geometry
  have hclosure : ∃ s : Bool, z ∈ closure (coupledDomain Q s p) := by
    rw [proxy_domain_eq_union B i, closure_union] at hz
    rcases hz with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  rcases hclosure with ⟨s, hzs⟩
  obtain ⟨_, hlower, hside⟩ := closure_coupledDomain_subset Q s p hzs
  have hflip : signedHeight (!s) z = -signedHeight s z := by
    cases s <;> simp [signedHeight, lateralSign]
  have hfirst := Q.first_lower (rootIndex p) rfl s z.re hstart
  have hrootle : rootIndex p ≤ p := by
    change 0 ≤ p.val
    omega
  have hrootgood : (Q.room (!s) (rootIndex p)).good z.re <
      (Q.room (!s) p).side z.re := by
    have hrootstart : (Q.room (!s) (rootIndex p)).start < z.re := by
      rw [Q.common_start]
      exact hstart
    have hrootordered := (Q.room (!s) (rootIndex p)).ordered z.re hrootstart
    have hrootcollar := (Q.room (!s) (rootIndex p)).collar_positive z.re hrootstart
    have hrootsideWidth := (Q.room (!s) (rootIndex p)).side_positive z.re hrootstart
    have hgoodroot : (Q.room (!s) (rootIndex p)).good z.re <
        (Q.room (!s) (rootIndex p)).side z.re := by
      rcases hrootordered with ⟨_, hmiddle, _⟩
      linarith
    exact hgoodroot.trans_le
      ((side_height_strictMono Q (!s) hstart).monotone hrootle)
  intro sign
  change signedHeight sign z ≤ (Q.room sign p).side z.re
  by_cases hsign : sign = s
  · subst sign
    exact hside
  · have hsign' : sign = !s := by
      cases s <;> cases sign <;> simp_all
    rw [hsign']
    change signedHeight (!s) z ≤ (Q.room (!s) p).side z.re
    exact le_of_lt (calc
      signedHeight (!s) z = -signedHeight s z := hflip
      _ ≤ -(Q.room s (rootIndex p)).lower z.re := by linarith
      _ ≤ (Q.room (!s) (rootIndex p)).good z.re := hfirst
      _ < (Q.room (!s) p).side z.re := hrootgood)

/-- Past one common point and one unit past the member's narrowing start, every cut frontier point off
the column is a zero of the proxy gauge. Source: 03-separation.tex:43–53,321–433,825–848. -/
theorem proxy_cut_frontier_clean_common (B : CoupledProxyFamily G) :
    ∃ T : ℝ, ∀ i col, T ≤ col → (B.narrowing i).geometry.commonStart + 1 ≤ col →
      ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | col < w.re}), z.re = col ∨ B.x i z = 0 := by
  classical
  obtain ⟨Tgeom, hgeom⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨Tproxy, hproxy⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let T := max Tgeom Tproxy
  have hTgeom : Tgeom ≤ T := le_max_left _ _
  have hTproxy : Tproxy ≤ T := le_max_right _ _
  refine ⟨T, ?_⟩
  intro i col hcol hstartcol z hz
  let Q := (B.narrowing i).geometry
  by_cases hcolz : z.re = col
  · exact Or.inl hcolz
  · right
    have hzcutcl : z ∈ closure (B.domain i ∩ {w : ℂ | col < w.re}) :=
      frontier_subset_closure hz
    have hcol_lt : col < z.re :=
      lt_of_le_of_ne (left_le_re_of_mem_proxy_cut_closure B hzcutcl) (Ne.symm hcolz)
    have hstart : Q.commonStart < z.re := by
      linarith
    have hzfront : z ∈ frontier (B.domain i) :=
      mem_proxy_frontier_of_mem_cut_frontier B hz hcolz
    have hzcl : z ∈ closure (B.domain i) := frontier_subset_closure hzfront
    have hznot : z ∉ B.domain i := by
      have hopen : IsOpen (B.domain i) := B.domain_open i
      simpa only [frontier, hopen.interior_eq, Set.mem_sdiff] using hzfront |>.2
    have hsideBounds := proxy_closure_below_both_outer_sides B i hzcl hstart
    have hsomeSide : ∃ sign, ¬ signedHeight sign z < (Q.room sign p).side z.re := by
      by_contra! hstrict
      apply hznot
      by_cases him : 0 ≤ z.im
      · exact ⟨true, mem_coupledDomain_of_nonneg_below_outer_side Q true p hstart
          (by simpa [signedHeight, lateralSign] using him) (hstrict true)⟩
      · exact ⟨false, mem_coupledDomain_of_nonneg_below_outer_side Q false p hstart
          (by simpa [signedHeight, lateralSign] using neg_nonneg.mpr (lt_of_not_ge him).le)
          (hstrict false)⟩
    obtain ⟨sign, hnotlt⟩ := hsomeSide
    have hside : signedHeight sign z = (Q.room sign p).side z.re :=
      le_antisymm (hsideBounds sign) (le_of_not_gt hnotlt)
    have hsidecl' := atHeight_mem_closure_coupledDomain Q sign p hstart
      (lower_root_lt_side Q sign p hstart).le le_rfl
    have hat : atHeight sign z.re ((Q.room sign p).side z.re) = z := by
      rw [← hside]
      exact atHeight_signedHeight sign z
    have hsidecl : z ∈ closure (coupledDomain Q sign p) := by
      rw [← hat]
      exact hsidecl'
    let V : Set ℂ := {w : ℂ | T < w.re}
    have hVopen : IsOpen V := by
      dsimp [V]
      exact isOpen_lt continuous_const Complex.continuous_re
    have hzV : z ∈ V := by
      dsimp [V]
      exact lt_of_le_of_lt hcol hcol_lt
    have hlogcut : z ∈ closure (B.domain i ∩ V) := by
      have h := hVopen.inter_closure ⟨hzV, hzcl⟩
      rwa [inter_comm] at h
    have hlogsub : closure (B.domain i ∩ V) ⊆ closure (B.domain i) :=
      closure_mono inter_subset_left
    have hlogpoint : ∀ w ∈ B.domain i ∩ V,
        (1 / 2 : ℝ) ≤ (B.logarithm i p w).re := by
      rintro w ⟨hwdomain, hwV⟩
      have hwdomain' := hwdomain
      obtain ⟨wSign, hwSign⟩ := hwdomain
      obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset wSign hwSign
      have href := (A.test i).geometry.reference_positive wSign j p w.re hband.1
      have hwgeom : A.geometry_error.value w.re < 1 / 4 :=
        hgeom w.re (hTgeom.trans hwV.le)
      have hwgeom' : (A.test i).geometry.error.value w.re < 1 / 4 :=
        (A.geometry_error_le_of_mem_room hband).trans_lt hwgeom
      have hwproxy : B.error.value w.re < 1 / 4 :=
        hproxy w.re (hTproxy.trans hwV.le)
      have hlower := proxy_logarithm_re_lower B le_rfl hwdomain'
      linarith
    have hlogcont : ContinuousOn (fun w : ℂ => (B.logarithm i p w).re)
        (closure (B.domain i)) :=
      Complex.continuous_re.comp_continuousOn
        (B.logarithm_holomorphic i p (Or.inl le_rfl)).continuousOn
    have hloghalf : (1 / 2 : ℝ) ≤ (B.logarithm i p z).re :=
      ContinuousWithinAt.closure_le hlogcut continuousWithinAt_const
        ((hlogcont z (hlogsub hlogcut)).mono (inter_subset_left.trans subset_closure))
        hlogpoint
    have hlogpos : 0 < (B.logarithm i p z).re := by linarith
    have hbar : DifferentiableAt ℂ (B.barrier i) z :=
      differentiableAt_proxy_barrier_of_log_re_pos_of_mem_closure B hzcl hlogpos
    have hxcont : ContinuousAt (B.x i) z := by
      change ContinuousAt (fun w => (B.barrier i w).re) z
      exact Complex.continuous_re.continuousAt.comp hbar.continuousAt
    exact proxy_x_eq_zero_of_side_height B hsidecl hside hxcont

end Hilbert16.Separation
