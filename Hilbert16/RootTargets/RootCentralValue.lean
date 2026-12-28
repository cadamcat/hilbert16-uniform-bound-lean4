import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootGeometry
import Hilbert16.RootTargets.RootPacket
/-!
# Central representatives on the first band

The retained lift determines one value wherever a central representative exists.
On the admitted open raw domains this agrees locally with the root packet,
so the same finite estimates apply. Source: 03-separation.tex:91–120,270–294.
-/

noncomputable section

namespace Hilbert16.RootTargets

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- At certified points the root jet agrees with every central representative.
Source: 03-separation.tex:91–120,270–294. -/
theorem rootValue_central_of_mem (E : PacketEvaluation C T) {side : Bool} {z : ℂ}
    (hz : z ∈ E.domain side (PacketLabel.root m)) :
    Nonempty (RepresentativeAt C.central (E.lift side C.firstBand) (T.input z)) ∧
      ∀ s : RepresentativeAt C.central (E.lift side C.firstBand) (T.input z),
        rootValue E z = s.value := by
  have htag : (E.raw side (PacketLabel.root m)).lift = E.lift side C.firstBand := by
    rw [← zero_band_raw_label C.firstBand_zero (0 : Space m)]
    exact E.raw_lift side C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  obtain ⟨W, r, _, hzW, hr, hloc⟩ := (E.raw side (PacketLabel.root m)).locally_represented z hz
  obtain ⟨hx, hjet⟩ := hloc z ⟨hzW, hz⟩
  let rawRep : RepresentativeAt (C.raw side (PacketLabel.root m)) (E.lift side C.firstBand)
      (T.input z) := ⟨r, hx, hr.trans htag⟩
  obtain ⟨s⟩ := C.root_coverage side r _ hx
  refine ⟨⟨⟨s.representative, s.contains, s.same_lift.trans rawRep.same_lift⟩⟩, fun s' => ?_⟩
  exact (rootValue_eq E hz).trans ((hjet []).trans (C.root_identity side _ _ rawRep s'))

private theorem sameRootLift (E : PacketEvaluation C T) (sign : Bool) :
    E.lift sign C.firstBand = E.lift true C.firstBand := by
  cases sign
  · exact E.root_lifts.symm
  · rfl

open Classical in
/-- Extend the value to every point with a representative of the retained central lift.
Source: 03-separation.tex:91–120,270–294. -/
def centralValue (E : PacketEvaluation C T) (z : ℂ) : ℂ :=
  if h : Nonempty (RepresentativeAt C.central (E.lift true C.firstBand) (T.input z))
  then h.some.value else rootValue E z

/-- Overlap agreement identifies this extension with every central representative.
Source: 03-separation.tex:91–120,270–294. -/
theorem centralValue_identity (E : PacketEvaluation C T) (sign : Bool) (z : ℂ)
    (s : RepresentativeAt C.central (E.lift sign C.firstBand) (T.input z)) :
    centralValue E z = s.value := by
  let r : RepresentativeAt C.central (E.lift true C.firstBand) (T.input z) :=
    ⟨s.representative, s.contains, s.same_lift.trans (sameRootLift E sign)⟩
  have h : Nonempty (RepresentativeAt C.central (E.lift true C.firstBand) (T.input z)) := ⟨r⟩
  rw [centralValue, dif_pos h]
  exact C.central.overlap h.some.representative s.representative
    (h.some.same_lift.trans (sameRootLift E sign).symm |>.trans s.same_lift.symm)
    ⟨h.some.contains, s.contains⟩

/-- The extension preserves the whole germ at every actually represented root point.
Source: 03-separation.tex:91–120,270–294. -/
theorem centralValue_eventuallyEq (E : PacketEvaluation C T) {sign : Bool} {z : ℂ}
    (hz : z ∈ E.domain sign (PacketLabel.root m)) : centralValue E =ᶠ[𝓝 z] rootValue E := by
  filter_upwards [(E.domain_open sign (PacketLabel.root m)).mem_nhds hz] with w hw
  obtain ⟨⟨r⟩, h⟩ := rootValue_central_of_mem E hw
  exact (centralValue_identity E sign w r).trans (h r).symm

/-- The same first-band packet can carry the pointwise central extension.
Source: 03-separation.tex:91–120,270–294. -/
def rootPacketWithCentralValue (E : PacketEvaluation C T) (sign : Bool) (H : RateThreshold m)
    (hcover : ∀ z ∈ T.admittedRegion H sign C.firstBand .band,
      z ∈ E.domain sign (PacketLabel.root m)) : CoupledPacket E sign C.firstBand 0 H := by
  let P := rootCoupledPacket E sign C.firstBand_zero H hcover
  have hlocal : ∀ z ∈ coupledDomain T.geometry sign C.firstBand, T.InWindow H z.re →
      centralValue E =ᶠ[𝓝 z] P.value := by
    intro z hz hw
    rw [coupledDomain_eq_below_side T.geometry sign C.firstBand_zero] at hz
    exact centralValue_eventuallyEq E (hcover z ⟨⟨hz.1, hz.2.le⟩, hw⟩)
  exact
    { P with
      value := centralValue E
      smooth := fun z hz hw => (P.smooth z hz hw).congr_of_eventuallyEq (hlocal z hz hw)
      central_holomorphic := fun z hz hw => (P.central_holomorphic z hz hw).congr (hlocal z hz.2 hw).symm
      interior_identity := fun j hj z hi hz hw =>
        (hlocal z hz hw).eq_of_nhds.trans (P.interior_identity j hj z hi hz hw)
      closed_interior_local := fun j hj z hi hz hw =>
        (hlocal z hz hw).trans (P.closed_interior_local j hj z hi hz hw)
      interpolation := fun j hj => (not_lt_root C.firstBand_zero hj).elim
      exact_defect := by
        intro z hz hw
        rw [(hlocal z hz hw).fderiv_eq]
        exact P.exact_defect z hz hw }

section Family

variable {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E)
  (U : FirstBandUniformData A E B)

/-- The windowed coverage follows from the actual family-bounds coverage.
Source: 03-separation.tex:91–120,270–294. -/
theorem central_coverage_of_root_bounds (labels : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (i : ι) (sign : Bool) (z : ℂ) (hz : z ∈ coupledDomain (A.test i).geometry sign C.firstBand)
    (hw : (A.test i).InWindow B.threshold z.re) :
    Nonempty (RepresentativeAt C.central ((E i).lift sign C.firstBand) ((A.test i).input z)) := by
  rw [coupledDomain_eq_below_side (A.test i).geometry sign C.firstBand_zero] at hz
  exact (rootValue_central_of_mem (E i) (root_cover_of_bounds B C.firstBand_zero labels i sign z
    ⟨⟨hz.1, hz.2.le⟩, hw⟩)).1

/-- At first band, the same family data support the central value on both sides.
Source: 03-separation.tex:91–120,270–294. -/
def rootFamilyWithCentralValue : CoupledFamily A E C.firstBand 0 where
  packet := fun i sign => rootPacketWithCentralValue (E i) sign B.threshold
    (root_cover_of_bounds B C.firstBand_zero U.raw_root i sign)
  __ := rootCoupledFamily A E C.firstBand_zero U.raw_root B

/-- The extension preserves every quantitative control of the canonical root family.
Source: 03-separation.tex:91–120,270–294. -/
def rootControlWithCentralValue : CoupledQuantitativeControl (rootFamilyWithCentralValue B U) := by
  let Q := rootQuantitativeControl A E C.firstBand_zero B U
  exact
    { Q with
      far := ⟨Q.far.threshold, Q.far.expressions, Q.far.packet_ready⟩
      value_overlap := fun _ _ _ => rfl
      inner_proxies := fun h => (Nat.ne_of_gt h C.firstBand_zero).elim }

/-- Each central representative gives the chosen first-band value on its lift.
Source: 03-separation.tex:91–120,270–294. -/
theorem rootFamily_central_identity (i : ι) (sign : Bool) (z : ℂ)
    (r : RepresentativeAt C.central ((E i).lift sign C.firstBand) ((A.test i).input z)) :
    ((rootFamilyWithCentralValue B U).packet i sign).value z = r.value :=
  centralValue_identity (E i) sign z r

end Family

end Hilbert16.RootTargets
