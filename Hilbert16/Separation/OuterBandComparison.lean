import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoverEndpoints
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyIdentities
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
/-!
The current outer band meets only its own pure piece and its immediately
preceding interpolation collar. The actual coupled rates and lifted raw
logarithms therefore retain the adjacent-band absolute comparison there,
including the upper entering-collar endpoint. Source: §3, lines 379–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A selected pure piece meeting the current outer band has its index. -/
theorem outer_band_closed_piece_index (geometry : AngularGeometry P)
    {sign : Bool} {j p : Fin m} {z : ℂ} (hjp : j ≤ p)
    (hband : z ∈ (geometry.room sign p).domain)
    (hpiece : z ∈ coupledClosedInterior geometry sign j p) : j = p := by
  by_contra hne
  have hjlt : j < p := lt_of_le_of_ne hjp hne
  have hcommon : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hband.1
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hjlt; omega
  let next : Fin m := ⟨j.val + 1, hjnext⟩
  have hnextpos : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hboundary := geometry.entering_boundary sign next hnextpos z.re hcommon
  rw [hprev] at hboundary
  have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjlt
  have hmono := (lower_height_strictMono geometry sign hcommon).monotone hnextp
  have hstop := hpiece.2.2 hjlt
  linarith only [hboundary, hmono, hstop, hband.2.1]

/-- A selected collar meeting the outer band is its entering collar. -/
theorem outer_band_collar_index (geometry : AngularGeometry P)
    {sign : Bool} {j p : Fin m} {z : ℂ} (hjp : j < p)
    (hband : z ∈ (geometry.room sign p).domain)
    (hcollar : z ∈ (geometry.room sign j).collar) : j.val + 1 = p.val := by
  have hcommon : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hband.1
  have hp : 0 < p.val := by change j.val < p.val at hjp; omega
  let prev : Fin m := ⟨p.val - 1, by omega⟩
  by_contra hne
  have hjprev : j < prev := by
    change j.val < p.val at hjp
    change j.val < p.val - 1
    omega
  have hsep := collar_edges_separated geometry sign hcommon hjprev
  have hboundary := geometry.entering_boundary sign p hp z.re hcommon
  change (geometry.room sign p).lower z.re =
    (geometry.room sign prev).good z.re - (geometry.room sign prev).collarWidth z.re at hboundary
  have hupper := (abs_lt.mp hcollar.2).2
  linarith only [hsep, hboundary, hupper, hband.2.1]

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- The actual full raw rates and logarithms inherit one adjacent-band
error throughout their current outer band, including the upper collar endpoint. -/
theorem fullCoupled_outer_band_comparison (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {r : Fin m} {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hpr : p ≤ r) (hband : z ∈ ((A.test i).geometry.room sign p).domain)
    (hd : z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p)
    (hjoin : ∀ (j : Fin m) (_hj : j < p), j.val + 1 = p.val →
      z ∈ ((A.test i).geometry.room sign j).collar →
      ‖((A.test i).geometry.determination sign j).logarithm r z -
        ((A.test i).geometry.determination sign p).logarithm r z‖ ≤ δ ∧
      ‖((A.test i).geometry.determination sign j).scale r z -
        ((A.test i).geometry.determination sign p).scale r z‖ ≤ δ) :
    ‖fullRawLog G i r z - ((A.test i).geometry.determination sign p).logarithm r z‖ ≤ δ ∧
      ‖fullCoupledRate G i r z - ((A.test i).geometry.determination sign p).scale r z‖ ≤ δ := by
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hd
  rcases (G.packet i sign).cover z horiginal with ⟨j, hjp, hpiece⟩ | ⟨j, hjp, hcollar⟩
  · have hj := outer_band_closed_piece_index (A.test i).geometry hjp hband hpiece
    subst j
    have hlog := (fullRawLog_eqOn G i sign r hd).trans
      (rawLateralLog_eventuallyEq_on_closed_piece G le_rfl hpiece r).eq_of_nhds
    have hrate := (fullCoupledRate_eqOn Q i sign r hpr horiginal).trans
      ((G.packet i sign).closed_rate_local p le_rfl r z hpr hpiece horiginal).eq_of_nhds
    simp only [hlog, hrate, sub_self, norm_zero]
    exact ⟨hδ, hδ⟩
  · have hindex := outer_band_collar_index (A.test i).geometry hjp hband hcollar
    have hnext : (⟨j.val + 1, by omega⟩ : Fin m) = p := Fin.ext hindex
    obtain ⟨hlog, hscale⟩ := hjoin j hjp hindex hcollar
    obtain ⟨θ, hθ, hcutoff⟩ := ((G.packet i sign).joinRule j hjp).real_range z hcollar
    constructor
    · rw [fullRawLog_on_collar G hjp hcollar hd, hnext, ← hcutoff]
      exact norm_affine_interpolation_sub_le hθ hlog (by simpa using hδ)
    · rw [fullCoupledRate_eqOn Q i sign r hpr horiginal,
        (G.packet i sign).rate_interpolation j hjp r z hpr hcollar horiginal,
        hnext, ← hcutoff]
      exact norm_affine_interpolation_sub_le hθ hscale (by simpa using hδ)


/-- One common permitted threshold gives exponentially vanishing absolute
raw rate and logarithm errors on every current outer room. No local
join-comparison premise or choice of a pure piece remains. -/
theorem exists_fullCoupled_outer_band_comparison_threshold
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (r : Fin m) z, p ≤ r →
        z ∈ ((A.test i).geometry.room sign p).domain →
        z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
        far.threshold.Ready (A.test i).path z.re →
        ‖fullRawLog G i r z - ((A.test i).geometry.determination sign p).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
          ‖fullCoupledRate G i r z - ((A.test i).geometry.determination sign p).scale r z‖ ≤
            K * Real.exp (-z.re) := by
  obtain ⟨comparison, D, hD, hQ, hcomparison⟩ := exists_adjacent_band_join_estimate G Q
  obtain ⟨far, hfar, hdamping⟩ := exists_join_damping_threshold G Q comparison hD.le
  refine ⟨far, 2 * G.bounds.constant, mul_pos (by norm_num) G.bounds.constant_positive,
    fun i u h => hQ i u (hfar i u h), ?_⟩
  intro i sign r z hpr hband hd hready
  apply fullCoupled_outer_band_comparison Q
    (mul_nonneg (mul_nonneg (by norm_num) G.bounds.constant_positive.le) (Real.exp_pos _).le)
    hpr hband hd
  intro j hj hindex hcollar
  have hnext : (⟨j.val + 1, by omega⟩ : Fin m) = p := Fin.ext hindex
  have hpath := (A.test i).geometry.commonStart_lt_of_mem_room hband
  have hJ : 0 ≤ (A.test i).path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign j z.re
        (far.room_ready i z.re hpath hready sign j)).le
  have hloss : 0 ≤ Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re :=
    mul_nonneg (Q.cutoffLoss.nonnegative _) hJ
  have hsmall : Real.exp (D * (A.test i).path.referenceLog p z.re -
      G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ≤ 2 * Real.exp (-z.re) :=
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right hloss)).trans
      (hdamping i j z.re hj.le hready hpath)
  have hbound : G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
      G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ≤
      (2 * G.bounds.constant) * Real.exp (-z.re) :=
    (mul_le_mul_of_nonneg_left hsmall G.bounds.constant_positive.le).trans_eq (by ring)
  have hprNat : p.val ≤ r.val + 1 := by change p.val ≤ r.val at hpr; omega
  obtain ⟨hlog, hscale⟩ := hcomparison i sign j hj r z hcollar hprNat (hfar i z.re hready)
  rw [hnext] at hlog hscale
  exact ⟨hlog.trans hbound, (hscale hpr).trans hbound⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.outer_band_closed_piece_index
#print axioms Hilbert16.Separation.outer_band_collar_index
#print axioms Hilbert16.Separation.fullCoupled_outer_band_comparison

#print axioms Hilbert16.Separation.exists_fullCoupled_outer_band_comparison_threshold
