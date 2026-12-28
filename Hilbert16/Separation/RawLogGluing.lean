import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogDecay
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootLogarithms
import Hilbert16.Separation.RootNarrowing
/-!
The actual interpolated logarithms glue across the central overlap after
narrowing the two root rooms. Their local formulas, smoothness and common
defect envelope persist on the full union, as in §3, lines 321–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Clipping a coupled domain imposes exactly one additional scalar lower
bound, because all its nonroot rooms already satisfy that bound. -/
theorem rootClipped_coupledDomain_eq_inter (geometry : AngularGeometry P)
    {root : Fin m} (hroot : root.val = 0) (sign : Bool) (p : Fin m) :
    coupledDomain (rootClippedGeometry geometry) sign p =
      coupledDomain geometry sign p ∩
        {z | -(geometry.room (!sign) root).good z.re / 4 < signedHeight sign z} := by
  ext z
  constructor
  · intro hz
    exact ⟨(rootClippedNarrowing geometry p).coupled_subset sign hz,
      rootClipped_coupled_height_lower geometry hroot hz⟩
  · rintro ⟨⟨j, hjp, hband, hstop⟩, hheight⟩
    refine ⟨j, hjp, ?_, hstop⟩
    refine ⟨hband.1, ?_, hband.2.2⟩
    change (if j.val = 0 then max ((geometry.room sign j).lower z.re)
      (-(geometry.room (!sign) j).good z.re / 4) else
        (geometry.room sign j).lower z.re) < signedHeight sign z
    split_ifs with hj
    · have heq : j = root := Fin.ext (hj.trans hroot.symm)
      subst j
      exact max_lt hband.2.1 hheight
    · exact hband.2.1

/-- Root clipping preserves openness of either coupled lateral domain. -/
theorem rootClipped_coupledDomain_isOpen (geometry : AngularGeometry P)
    {root : Fin m} (hroot : root.val = 0) (sign : Bool) (p : Fin m)
    (hopen : IsOpen (coupledDomain geometry sign p)) :
    IsOpen (coupledDomain (rootClippedGeometry geometry) sign p) := by
  rw [rootClipped_coupledDomain_eq_inter geometry hroot sign p]
  exact hopen.inter (isOpen_lt
    (((geometry.room (!sign) root).continuous_good.comp Complex.continuous_re).neg.div_const 4)
    (continuous_const.mul Complex.continuous_im))

/-- Every strict pure piece is also a closed pure piece. -/
theorem coupledInterior_subset_closedInterior (geometry : AngularGeometry P)
    (sign : Bool) (j p : Fin m) :
    coupledInterior geometry sign j p ⊆ coupledClosedInterior geometry sign j p := by
  rintro z ⟨hband, hprevious, hfollowing⟩
  exact ⟨hband, fun h => (hprevious h).le, fun h => (hfollowing h).le⟩

variable {Tag : Type} {n : ℕ} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every prescribed raw logarithm agrees across the entire clipped
lateral overlap, including indices preceding the coupling. -/
theorem rawLateralLog_eq_on_rootClipped_overlap (G : CoupledFamily A E p ell)
    (i : ι) (l : Fin m) :
    EqOn (rawLateralLog G i true l) (rawLateralLog G i false l)
      (coupledDomain (rootClippedGeometry (A.test i).geometry) true p ∩
        coupledDomain (rootClippedGeometry (A.test i).geometry) false p) := by
  intro z hz
  obtain ⟨hleft, hright⟩ := rootClipped_overlap_in_root_interiors
    (A.test i).geometry C.firstBand_zero hz
  have hrootp : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  calc
    _ = ((A.test i).geometry.determination true C.firstBand).logarithm l z :=
      (rawLateralLog_eventuallyEq_on_closed_piece G hrootp
        (coupledInterior_subset_closedInterior _ _ _ _ hleft) l).eq_of_nhds
    _ = ((A.test i).geometry.determination false C.firstBand).logarithm l z :=
      root_logarithms_eq (E i) hleft.1 hright.1 l
    _ = _ := (rawLateralLog_eventuallyEq_on_closed_piece G hrootp
      (coupledInterior_subset_closedInterior _ _ _ _ hright) l).eq_of_nhds.symm

/-- The actual raw logarithm on the full clipped union. -/
noncomputable def fullRawLog (G : CoupledFamily A E p ell) (i : ι) (l : Fin m) : ℂ → ℂ :=
  lateralGlue (fun sign => coupledDomain (rootClippedGeometry (A.test i).geometry) sign p)
    (fun sign => rawLateralLog G i sign l)

/-- The full raw logarithm retains either actual lateral representative. -/
theorem fullRawLog_eqOn (G : CoupledFamily A E p ell) (i : ι) (sign : Bool) (l : Fin m) :
    EqOn (fullRawLog G i l) (rawLateralLog G i sign l)
      (coupledDomain (rootClippedGeometry (A.test i).geometry) sign p) :=
  lateralGlue_eqOn (rawLateralLog_eq_on_rootClipped_overlap G i l) sign

/-- The full clipped union is open. -/
theorem rootClipped_fullCoupledDomain_isOpen (Q : CoupledQuantitativeControl G) (i : ι) :
    IsOpen (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) := by
  have heq : fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p =
      ⋃ sign, coupledDomain (rootClippedGeometry (A.test i).geometry) sign p := by
    ext z
    simp only [fullCoupledDomain, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  exact isOpen_iUnion fun sign => rootClipped_coupledDomain_isOpen
    (A.test i).geometry C.firstBand_zero sign p (Q.domains_open i sign)

/-- On either clipped side the glued logarithm retains the whole germ
of its original interpolated lateral representative. -/
theorem fullRawLog_eventuallyEq (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p) (l : Fin m) :
    fullRawLog G i l =ᶠ[𝓝 z] rawLateralLog G i sign l :=
  lateralGlue_eventuallyEq
    (fun s => rootClipped_coupledDomain_isOpen (A.test i).geometry
      C.firstBand_zero s p (Q.domains_open i s))
    (rawLateralLog_eq_on_rootClipped_overlap G i l) hz

/-- The actual full raw logarithms are continuously differentiable on
the open clipped union. -/
theorem contDiffOn_fullRawLog (Q : CoupledQuantitativeControl G) (i : ι) (l : Fin m) :
    ContDiffOn ℝ 1 (fullRawLog G i l)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p) :=
  contDiffOn_lateralGlue
    (fun sign => rootClipped_coupledDomain_isOpen (A.test i).geometry
      C.firstBand_zero sign p (Q.domains_open i sign))
    (rawLateralLog_eq_on_rootClipped_overlap G i l)
    (fun sign => ((contDiffOn_rawLateralLog G i sign l).of_le (by simp)).mono
      ((rootClippedNarrowing (A.test i).geometry p).coupled_subset sign))

/-- On a pure piece the full raw logarithm has the exact prescribed value. -/
theorem fullRawLog_on_piece (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hjp : j ≤ p)
    (hz : z ∈ coupledInterior (A.test i).geometry sign j p)
    (hd : z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p) (l : Fin m) :
    fullRawLog G i l z = ((A.test i).geometry.determination sign j).logarithm l z :=
  (fullRawLog_eqOn G i sign l hd).trans
    (rawLateralLog_eventuallyEq_on_closed_piece G hjp
      (coupledInterior_subset_closedInterior _ _ _ _ hz) l).eq_of_nhds

/-- On a selected collar the full raw logarithm keeps the original
two-piece interpolation with its actual selected cutoff. -/
theorem fullRawLog_on_collar (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hj : j < p)
    (hz : z ∈ ((A.test i).geometry.room sign j).collar)
    (hd : z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p) (l : Fin m) :
    fullRawLog G i l z =
      (1 - ((G.packet i sign).joinRule j hj).value z) *
        ((A.test i).geometry.determination sign j).logarithm l z +
      ((G.packet i sign).joinRule j hj).value z *
        ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm l z :=
  (fullRawLog_eqOn G i sign l hd).trans
    (rawLateralLog_eventuallyEq_on_collar G hj hz l).eq_of_nhds

/-- Gluing preserves the actual lateral derivative defect. -/
theorem pathDefect_fullRawLog (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p) (l : Fin m) :
    pathDefect (fullRawLog G i l) z = pathDefect (rawLateralLog G i sign l) z :=
  pathDefect_congr (fullRawLog_eventuallyEq Q hz l)

/-- One common exponential envelope controls every retained or preceding
full raw-logarithm defect on the clipped union in the forward window. -/
theorem exists_fullRawLog_defect_decay (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (r : Fin m) z, p.val ≤ r.val + 1 →
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (fullRawLog G i r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, hQ, hbound⟩ := exists_rawLateralLog_defect_decay G Q
  refine ⟨far, K, hK, hQ, ?_⟩
  rintro i r z hpr ⟨sign, hz⟩ hanchor hready
  rw [pathDefect_fullRawLog Q hz r]
  exact hbound i sign r z hpr
    ((rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz) hanchor hready

end Hilbert16.Separation

#print axioms Hilbert16.Separation.rootClipped_coupledDomain_eq_inter
#print axioms Hilbert16.Separation.rootClipped_coupledDomain_isOpen
#print axioms Hilbert16.Separation.rawLateralLog_eq_on_rootClipped_overlap
#print axioms Hilbert16.Separation.contDiffOn_fullRawLog
#print axioms Hilbert16.Separation.fullRawLog_on_piece
#print axioms Hilbert16.Separation.fullRawLog_on_collar
#print axioms Hilbert16.Separation.pathDefect_fullRawLog
#print axioms Hilbert16.Separation.exists_fullRawLog_defect_decay
