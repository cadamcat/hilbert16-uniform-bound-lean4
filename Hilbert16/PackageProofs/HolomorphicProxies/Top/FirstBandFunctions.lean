import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandMatching
/-!
# Common first-band functions

Matching lateral logarithms give one holomorphic logarithm and scale on the
union of the actual first-band rooms. Their values are the original prescribed
determinations. The coupled packet values also glue smoothly on their domains.
Source: 03-separation.tex:117–120,270–277,321–331.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Select the positive lateral representative wherever its domain contains
the point. Matching on overlaps makes this choice immaterial there. -/
def lateralGlue (U : Bool → Set ℂ) (f : Bool → ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ U true then f true z else f false z

/-- The common function agrees with either representative on its domain. -/
theorem lateralGlue_eqOn {U : Bool → Set ℂ} {f : Bool → ℂ → ℂ}
    (hmatch : EqOn (f true) (f false) (U true ∩ U false)) (sign : Bool) :
    EqOn (lateralGlue U f) (f sign) (U sign) := by
  classical
  intro z hz
  cases sign with
  | false =>
    by_cases htrue : z ∈ U true
    · simpa only [lateralGlue, ite_eq_left htrue] using hmatch ⟨htrue, hz⟩
    · simp only [lateralGlue, ite_eq_right htrue]
  | true => simp only [lateralGlue, ite_eq_left hz]

/-- On each open domain the common function locally equals that branch. -/
theorem lateralGlue_eventuallyEq {U : Bool → Set ℂ} {f : Bool → ℂ → ℂ}
    (hopen : ∀ sign, IsOpen (U sign))
    (hmatch : EqOn (f true) (f false) (U true ∩ U false))
    {sign : Bool} {z : ℂ} (hz : z ∈ U sign) :
    lateralGlue U f =ᶠ[𝓝 z] f sign := by
  filter_upwards [(hopen sign).mem_nhds hz] with w hw
  exact lateralGlue_eqOn hmatch sign hw

/-- Gluing matching smooth functions on open sets preserves smoothness. -/
theorem contDiffOn_lateralGlue {U : Bool → Set ℂ} {f : Bool → ℂ → ℂ}
    (hopen : ∀ sign, IsOpen (U sign))
    (hmatch : EqOn (f true) (f false) (U true ∩ U false))
    (hsmooth : ∀ sign, ContDiffOn ℝ 1 (f sign) (U sign)) :
    ContDiffOn ℝ 1 (lateralGlue U f) {z | ∃ sign, z ∈ U sign} := by
  rintro z ⟨sign, hz⟩
  have hbranch := (hsmooth sign).congr (lateralGlue_eqOn hmatch sign)
  exact ((hbranch z hz).contDiffAt ((hopen sign).mem_nhds hz)).contDiffWithinAt

/-- Continuous room boundaries define an open room. -/
theorem bandRoom_domain_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))

/-- At depth zero the coupled domain consists of its single room below
the side; there is no interpolated inner band. -/
theorem firstBand_coupledDomain_eq {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool)
    {p : Fin m} (hp : p.val = 0) :
    coupledDomain geometry sign p =
      {z ∈ (geometry.room sign p).domain |
        signedHeight sign z < (geometry.room sign p).side z.re} := by
  ext z
  constructor
  · rintro ⟨j, hj, hz, hside⟩
    have heq : j = p := Fin.ext (by have : j.val ≤ p.val := hj; omega)
    subst j
    exact ⟨hz, by simpa only [lt_self_iff_false, ite_false] using hside⟩
  · rintro ⟨hz, hside⟩
    exact ⟨p, le_rfl, hz, by simpa only [lt_self_iff_false, ite_false] using hside⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- The prescribed common logarithm is selected on the actual room union. -/
def firstBandLog (T : PacketTest F n b R) (p l : Fin m) : ℂ → ℂ :=
  lateralGlue (fun sign => (T.geometry.room sign p).domain)
    (fun sign => (T.geometry.determination sign p).logarithm l)

/-- Exponentiate the prescribed common lift to obtain the common scale. -/
def firstBandScale (T : PacketTest F n b R) (p l : Fin m) (z : ℂ) : ℂ :=
  Complex.exp (firstBandLog T p l z)

/-- No branch change is introduced by the common logarithm. -/
theorem firstBandLog_eqOn {T : PacketTest F n b R} (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) (l : Fin m) (sign : Bool) :
    EqOn (firstBandLog T p l) ((T.geometry.determination sign p).logarithm l)
      (T.geometry.room sign p).domain := by
  have hp' : p = C.firstBand := Fin.ext (hp.trans C.firstBand_zero.symm)
  subst p
  exact lateralGlue_eqOn (fun _ hz => firstBand_logarithms_eq E hz.1 hz.2 l) sign

/-- The common lifted logarithm is holomorphic throughout the full room
union, before any subsequent angular narrowing. -/
theorem firstBandLog_analyticOnNhd {T : PacketTest F n b R} (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) (l : Fin m) :
    AnalyticOnNhd ℂ (firstBandLog T p l)
      {z | ∃ sign, z ∈ (T.geometry.room sign p).domain} := by
  rintro z ⟨sign, hz⟩
  have heq : firstBandLog T p l =ᶠ[𝓝 z]
      (T.geometry.determination sign p).logarithm l := by
    filter_upwards [(bandRoom_domain_isOpen (T.geometry.room sign p)).mem_nhds hz] with w hw
    exact firstBandLog_eqOn E hp l sign hw
  exact (firstBand_logarithm_analyticAt E sign hp hz l).congr heq.symm

/-- The common scale is holomorphic on the same actual room union. -/
theorem firstBandScale_analyticOnNhd {T : PacketTest F n b R} (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) (l : Fin m) :
    AnalyticOnNhd ℂ (firstBandScale T p l)
      {z | ∃ sign, z ∈ (T.geometry.room sign p).domain} := by
  intro z hz
  exact (firstBandLog_analyticOnNhd E hp l z hz).cexp'

variable {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- The uncorrected common scale is exactly the original packet rate on
each first-band coupled domain. -/
theorem firstBandScale_eq_rate (G : CoupledFamily A E p ell) (hp : p.val = 0)
    (i : ι) (sign : Bool) (l : Fin m) (hl : p ≤ l) :
    EqOn (firstBandScale (A.test i) p l) ((G.packet i sign).rate l)
      (coupledDomain (A.test i).geometry sign p) := by
  intro z hz
  have hroom := ((firstBand_coupledDomain_eq (A.test i).geometry sign hp).subset hz).1
  have hinterior : z ∈ coupledInterior (A.test i).geometry sign p p :=
    ⟨hroom, fun h => by omega, fun h => (lt_irrefl p h).elim⟩
  calc
    firstBandScale (A.test i) p l z =
        ((A.test i).geometry.determination sign p).scale l z :=
      congrArg Complex.exp (firstBandLog_eqOn (E i) hp l sign hroom)
    _ = (G.packet i sign).rate l z :=
      ((G.packet i sign).rate_piece p le_rfl l z hl hinterior hz).symm

/-- The actual coupled values glued across their original overlap. -/
def fullCoupledValue (G : CoupledFamily A E p ell) (i : ι) : ℂ → ℂ :=
  lateralGlue (fun sign => coupledDomain (A.test i).geometry sign p)
    (fun sign => (G.packet i sign).value)

/-- Either lateral original packet is recovered on its own domain. -/
theorem fullCoupledValue_eqOn (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) :
    EqOn (fullCoupledValue G i) (G.packet i sign).value
      (coupledDomain (A.test i).geometry sign p) :=
  lateralGlue_eqOn (Q.value_overlap i) sign

/-- The common value is smooth at every window point of the full open
coupled domain. -/
theorem contDiffOn_fullCoupledValue (Q : CoupledQuantitativeControl G) (i : ι) :
    ∀ z ∈ fullCoupledDomain (A.test i).geometry p,
      (A.test i).InWindow G.bounds.threshold z.re →
      ContDiffAt ℝ 1 (fullCoupledValue G i) z := by
  rintro z ⟨sign, hz⟩ hwin
  exact ((G.packet i sign).smooth z hz hwin).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem ((Q.domains_open i sign).mem_nhds hz)
      (fullCoupledValue_eqOn Q i sign))

/-- A closure retained inside the original domain and in the window inherits
continuity of the common value, without requiring continuity on the old
boundary. -/
theorem continuousOn_fullCoupledValue_closure (Q : CoupledQuantitativeControl G)
    (i : ι) {V : Set ℂ} (hV : closure V ⊆ fullCoupledDomain (A.test i).geometry p)
    (hwin : ∀ z ∈ closure V, (A.test i).InWindow G.bounds.threshold z.re) :
    ContinuousOn (fullCoupledValue G i) (closure V) :=
  fun z hz => (contDiffOn_fullCoupledValue Q i z (hV hz) (hwin z hz)).continuousAt.continuousWithinAt

end Hilbert16.PackageProofs.HolomorphicProxies
