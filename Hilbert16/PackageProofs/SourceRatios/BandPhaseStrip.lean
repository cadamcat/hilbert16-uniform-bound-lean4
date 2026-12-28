import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.SourceRatios.InnerSourceCosines
/-!
# Principal angular strip on original bands

Source: 03-separation.tex:379–433,640–712.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

private theorem abs_lt_pi_div_two_of_cos_pos_on_interval
    {f : ℝ → ℝ} {lo hi a b : ℝ} (hf : ContinuousOn f (Ioo lo hi))
    (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi)
    (hcos : ∀ t ∈ Ioo lo hi, 0 < Real.cos (f t))
    (hanchor : |f a| < Real.pi / 2) : |f b| < Real.pi / 2 := by
  have hsub : uIcc a b ⊆ Ioo lo hi := ordConnected_Ioo.uIcc_subset ha hb
  have hcont := hf.mono hsub
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hanchor
  apply abs_lt.mpr
  constructor
  · by_contra h
    have hbound : f b ≤ -(Real.pi / 2) := le_of_not_gt h
    obtain ⟨t, ht, heq⟩ := intermediate_value_uIcc hcont
      (show -(Real.pi / 2) ∈ uIcc (f a) (f b) from
        mem_uIcc.mpr (Or.inr ⟨hbound, hlo.le⟩))
    have hpositive := hcos t (hsub ht)
    simpa only [heq, Real.cos_neg, Real.cos_pi_div_two, lt_self_iff_false] using hpositive
  · by_contra h
    have hbound : Real.pi / 2 ≤ f b := le_of_not_gt h
    obtain ⟨t, ht, heq⟩ := intermediate_value_uIcc hcont
      (show Real.pi / 2 ∈ uIcc (f a) (f b) from
        mem_uIcc.mpr (Or.inl ⟨hhi.le, hbound⟩))
    have hpositive := hcos t (hsub ht)
    simpa only [heq, Real.cos_pi_div_two, lt_self_iff_false] using hpositive

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every retained lifted logarithm stays in the principal angular
strip throughout its entire original band. Positive real buffers
prevent crossing either edge of that strip. -/
theorem abs_logarithm_im_lt_pi_div_two_on_band (geometry : AngularGeometry P)
    {sign : Bool} {j r : Fin m} {z : ℂ} (hjr : j ≤ r)
    (hz : z ∈ (geometry.room sign j).domain) (herror : geometry.error.value z.re ≤ 1) :
    |((geometry.determination sign j).logarithm r z).im| < Real.pi / 2 := by
  let u := z.re
  let room := geometry.room sign j
  let phase := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j r u
  have hgood := Hilbert16.PackageProofs.HolomorphicProxies.good_height_mem_band room hz.1
  have hgoodmem := (Hilbert16.PackageProofs.HolomorphicProxies.atHeight_mem_band_iff room _ _).mp hgood
  have hv : signedHeight sign z ∈ Ioo (room.lower u) (room.upper u) := hz.2
  have hband (t : ℝ) (ht : t ∈ Ioo (room.lower u) (room.upper u)) :
      atHeight sign u t ∈ room.domain := (Hilbert16.PackageProofs.HolomorphicProxies.atHeight_mem_band_iff room _ _).mpr ⟨hz.1, ht⟩
  have hcont : ContinuousOn phase (Ioo (room.lower u) (room.upper u)) :=
    fun t ht => (Hilbert16.PackageProofs.HolomorphicProxies.hasDerivAt_signedPhase geometry (hband t ht)).continuousAt.continuousWithinAt
  have hcos (t : ℝ) (ht : t ∈ Ioo (room.lower u) (room.upper u)) :
      0 < Real.cos (phase t) := by
    have hscale := Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band geometry hjr (hband t ht)
    have hraw : 0 < Real.cos
        (((geometry.determination sign j).logarithm r (atHeight sign u t)).im) := by
      simp only [BandDetermination.scale, Complex.exp_re] at hscale
      nlinarith [Real.exp_pos
        (((geometry.determination sign j).logarithm r (atHeight sign u t)).re)]
    cases sign <;> simpa [phase, Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign] using hraw
  have hgoodpos := (room.collar_small u hz.1).1
  have hnonnegative := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_nonnegative geometry hgood hjr hgoodpos.le herror
  have hcompare := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_le_owning geometry hgood hjr hgoodpos.le herror
  have hown := (geometry.good_phase sign j u hz.1).2
  have hanchor : |phase (room.good u)| < Real.pi / 2 := by
    rw [abs_of_nonneg hnonnegative]
    exact hcompare.trans_lt hown
  have hphase := abs_lt_pi_div_two_of_cos_pos_on_interval hcont hgoodmem.2 hv hcos hanchor
  cases sign <;>
    simpa [phase, Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign, u, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_signedHeight] using hphase

end Hilbert16.PackageProofs.SourceRatios
