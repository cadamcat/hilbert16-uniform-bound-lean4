import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.UniversalRoomWidth.RoomSlices
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages.UniversalRoomWidth

open Hilbert16.Blueprint Set

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem lastClock_real {l : Fin k} (hl : F.freeNode l = P.smallestNode)
    {u : ℝ} (hu : P.start < u) : P.freeLog u l = Complex.exp u := by
  apply Complex.ext
  · simpa only [Complex.exp_re, Complex.ofReal_re, Complex.ofReal_im,
      Real.cos_zero, mul_one] using
      (P.free_agreement l u hu).symm.trans (by rw [hl, P.smallest_log u hu])
  · simp [P.freeLog_real u hu l, Complex.exp_im]

theorem lastClock_on_slice (geometry : AngularGeometry P) (sign : Bool)
    {l : Fin k} (hl : F.freeNode l = P.smallestNode)
    {u : ℝ} (hu : geometry.commonStart < u) {v : ℝ}
    (hv : v ∈ slices geometry sign u) :
    P.freeLog (atHeight sign u v) l = Complex.exp (atHeight sign u v) := by
  let S : Set ℂ := atHeight sign u '' slices geometry sign u
  have hcont : Continuous (atHeight sign u) := by
    unfold atHeight
    fun_prop
  have hS : S ⊆ P.domain := by
    rintro w ⟨t, ht, rfl⟩
    obtain ⟨j, hj⟩ := slices_room geometry sign hu ht
    exact geometry.path_domain sign j hj
  have hpre : IsPreconnected S := (slices_preconnected geometry sign hu).image _ hcont.continuousOn
  have hzero : (u : ℂ) ∈ S := by
    refine ⟨0, zero_mem_slices geometry sign hu, ?_⟩
    simp [atHeight]
  have hpath : P.start < u := lt_of_le_of_lt geometry.path_start hu
  have hclosure : (u : ℂ) ∈ closure
      ({w | P.freeLog w l = Complex.exp w} \ {(u : ℂ)}) := by
    apply closure_mono (s := Complex.ofReal '' Ioi u) ?_
      (mem_closure_image Complex.continuous_ofReal.continuousAt (by simp))
    rintro w ⟨t, ht, rfl⟩
    refine ⟨lastClock_real hl (hpath.trans ht), ?_⟩
    simpa only [mem_singleton_iff, Complex.ofReal_inj] using ne_of_gt ht
  have hf : AnalyticOnNhd ℂ (fun w => P.freeLog w l) S :=
    (analyticOnNhd_pi_iff.1 P.freeLog_analytic l).mono hS
  exact hf.eqOn_of_preconnected_of_mem_closure
    analyticOnNhd_cexp hpre hzero hclosure ⟨v, hv, rfl⟩

theorem doubleExp_re_pos_on_slice (geometry : AngularGeometry P) (sign : Bool)
    {u : ℝ} (hu : geometry.commonStart < u) {v : ℝ}
    (hv : v ∈ slices geometry sign u) :
    0 < (Complex.exp (Complex.exp (atHeight sign u v))).re := by
  obtain ⟨l, hl⟩ := P.smallest_free
  obtain ⟨j, hj⟩ := slices_room geometry sign hu hv
  have hji : j ≤ P.smallestNode := by
    have := P.smallest_last
    have := j.isLt
    change j.val ≤ P.smallestNode.val
    omega
  have hbuf := geometry.retained_buffer sign j P.smallestNode _ hji hj
  have hpos : 0 < P.scale P.smallestNode u /
      (1 + P.referenceLog P.smallestNode u) ^ geometry.bufferPower := by
    apply div_pos (Real.exp_pos _)
    apply pow_pos
    have := geometry.reference_positive sign j P.smallestNode u
      (by rwa [geometry.common_start])
    linarith
  have hid := (geometry.determination sign j).free_identity _
    (geometry.domain_inside sign j hj) l
  rw [hl] at hid
  simp only [BandDetermination.scale, hid, lastClock_on_slice geometry sign hl hu hv,
    atHeight_re] at hbuf
  exact hpos.trans_le hbuf

end Hilbert16.OrdinaryPacketPackages.UniversalRoomWidth
