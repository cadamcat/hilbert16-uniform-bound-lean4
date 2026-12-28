import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
The actual coupled value and retained rates on the union of the two
lateral domains, with their original local formulas and value defect.
These are the common functions used in §3, lines 270–294 and 321–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- Select the positive lateral representative wherever it is defined. -/
noncomputable def lateralGlue (U : Bool → Set ℂ) (f : Bool → ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ U true then f true z else f false z

/-- Matching lateral representatives retain their actual values on both
domains, including their overlap. -/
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

/-- On an open lateral domain the glued function agrees with its original
representative on an entire neighborhood. -/
theorem lateralGlue_eventuallyEq {U : Bool → Set ℂ} {f : Bool → ℂ → ℂ}
    (hopen : ∀ sign, IsOpen (U sign))
    (hmatch : EqOn (f true) (f false) (U true ∩ U false))
    {sign : Bool} {z : ℂ} (hz : z ∈ U sign) :
    lateralGlue U f =ᶠ[𝓝 z] f sign := by
  filter_upwards [(hopen sign).mem_nhds hz] with w hw
  exact lateralGlue_eqOn hmatch sign hw

/-- The actual lateral gluing preserves first-order smoothness throughout
the full open union. -/
theorem contDiffOn_lateralGlue {U : Bool → Set ℂ} {f : Bool → ℂ → ℂ}
    (hopen : ∀ sign, IsOpen (U sign))
    (hmatch : EqOn (f true) (f false) (U true ∩ U false))
    (hsmooth : ∀ sign, ContDiffOn ℝ 1 (f sign) (U sign)) :
    ContDiffOn ℝ 1 (lateralGlue U f) {z | ∃ sign, z ∈ U sign} := by
  rintro z ⟨sign, hz⟩
  have hbranch := (hsmooth sign).congr (lateralGlue_eqOn hmatch sign)
  exact ((hbranch z hz).contDiffAt ((hopen sign).mem_nhds hz)).contDiffWithinAt

/-- The full real derivative is the derivative of either actual local
representative on its open domain. -/
theorem fderiv_lateralGlue {U : Bool → Set ℂ} {f : Bool → ℂ → ℂ}
    (hopen : ∀ sign, IsOpen (U sign))
    (hmatch : EqOn (f true) (f false) (U true ∩ U false))
    {sign : Bool} {z : ℂ} (hz : z ∈ U sign) :
    fderiv ℝ (lateralGlue U f) z = fderiv ℝ (f sign) z :=
  (lateralGlue_eventuallyEq hopen hmatch hz).fderiv_eq

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual coupled value on the full lateral union. -/
noncomputable def fullCoupledValue (G : CoupledFamily A E p ell) (i : ι) : ℂ → ℂ :=
  lateralGlue (fun sign => coupledDomain (A.test i).geometry sign p)
    (fun sign => (G.packet i sign).value)

/-- The actual retained coupled rate on the same full lateral union. -/
noncomputable def fullCoupledRate (G : CoupledFamily A E p ell) (i : ι) (l : Fin m) : ℂ → ℂ :=
  lateralGlue (fun sign => coupledDomain (A.test i).geometry sign p)
    (fun sign => (G.packet i sign).rate l)

/-- The two open lateral domains give an open full domain. -/
theorem fullCoupledDomain_isOpen (Q : CoupledQuantitativeControl G) (i : ι) :
    IsOpen (fullCoupledDomain (A.test i).geometry p) := by
  have heq : fullCoupledDomain (A.test i).geometry p =
      ⋃ sign, coupledDomain (A.test i).geometry sign p := by
    ext z
    simp only [fullCoupledDomain, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  exact isOpen_iUnion (Q.domains_open i)

/-- The glued value retains either actual packet value on its own domain. -/
theorem fullCoupledValue_eqOn (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) :
    EqOn (fullCoupledValue G i) (G.packet i sign).value
      (coupledDomain (A.test i).geometry sign p) :=
  lateralGlue_eqOn (Q.value_overlap i) sign

/-- The actual full coupled value is smooth on the open lateral union at the points of the
forward window, where the packet values are read.
Source: 03-separation.tex:91–112,270–294. -/
theorem contDiffOn_fullCoupledValue (Q : CoupledQuantitativeControl G) (i : ι) :
    ∀ z ∈ fullCoupledDomain (A.test i).geometry p,
      (A.test i).InWindow G.bounds.threshold z.re →
      ContDiffAt ℝ 1 (fullCoupledValue G i) z := by
  rintro z ⟨sign, hz⟩ hwin
  exact ((G.packet i sign).smooth z hz hwin).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem ((Q.domains_open i sign).mem_nhds hz)
      (fullCoupledValue_eqOn Q i sign))

/-- The full coupled derivative is the original lateral packet derivative. -/
theorem fderiv_fullCoupledValue (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p) :
    fderiv ℝ (fullCoupledValue G i) z = fderiv ℝ (G.packet i sign).value z :=
  fderiv_lateralGlue (Q.domains_open i) (Q.value_overlap i) hz

/-- The glued value has exactly the given finite sum of actual source
terms on either lateral domain in the forward window. -/
theorem fullCoupledValue_exact_defect (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    fderiv ℝ (fullCoupledValue G i) z Complex.I -
        Complex.I * fderiv ℝ (fullCoupledValue G i) z 1 =
      ∑ q, ((G.packet i sign).source q).value z := by
  rw [fderiv_fullCoupledValue Q hz]
  exact (G.packet i sign).exact_defect z hz hwin

/-- Actual source sums from both sides agree wherever their coupled
domains overlap; the individual source enumerations need not agree. -/
theorem coupled_source_sums_eq_on_overlap (Q : CoupledQuantitativeControl G)
    {i : ι} {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry true p ∩
      coupledDomain (A.test i).geometry false p)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    (∑ q, ((G.packet i true).source q).value z) =
      ∑ q, ((G.packet i false).source q).value z :=
  (fullCoupledValue_exact_defect Q hz.1 hwin).symm.trans
    (fullCoupledValue_exact_defect Q hz.2 hwin)

/-- Every retained full rate is exactly the actual lateral rate. -/
theorem fullCoupledRate_eqOn (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool)
    (l : Fin m) (hl : p ≤ l) :
    EqOn (fullCoupledRate G i l) ((G.packet i sign).rate l)
      (coupledDomain (A.test i).geometry sign p) :=
  lateralGlue_eqOn (Q.rate_overlap i l hl) sign

/-- Retained rates remain smooth when glued on the full open domain. -/
theorem contDiffOn_fullCoupledRate (Q : CoupledQuantitativeControl G) (i : ι)
    (l : Fin m) (hl : p ≤ l) :
    ContDiffOn ℝ 1 (fullCoupledRate G i l) (fullCoupledDomain (A.test i).geometry p) :=
  contDiffOn_lateralGlue (Q.domains_open i) (Q.rate_overlap i l hl)
    (fun sign => (G.packet i sign).rate_smooth l hl)

/-- The full retained-rate derivative is the actual lateral derivative. -/
theorem fderiv_fullCoupledRate (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {l : Fin m} {z : ℂ} (hl : p ≤ l)
    (hz : z ∈ coupledDomain (A.test i).geometry sign p) :
    fderiv ℝ (fullCoupledRate G i l) z = fderiv ℝ ((G.packet i sign).rate l) z :=
  fderiv_lateralGlue (Q.domains_open i) (Q.rate_overlap i l hl) hz

/-- A retained closure lying in the original full domain and in the window inherits continuity
of the actual full value, without assuming continuity at its old boundary. -/
theorem continuousOn_fullCoupledValue_closure (Q : CoupledQuantitativeControl G)
    (i : ι) {V : Set ℂ} (hV : closure V ⊆ fullCoupledDomain (A.test i).geometry p)
    (hwin : ∀ z ∈ closure V, (A.test i).InWindow G.bounds.threshold z.re) :
    ContinuousOn (fullCoupledValue G i) (closure V) :=
  fun z hz => (contDiffOn_fullCoupledValue Q i z (hV hz) (hwin z hz)).continuousAt.continuousWithinAt

end Hilbert16.Separation

#print axioms Hilbert16.Separation.lateralGlue_eqOn
#print axioms Hilbert16.Separation.contDiffOn_lateralGlue
#print axioms Hilbert16.Separation.fullCoupledDomain_isOpen
#print axioms Hilbert16.Separation.contDiffOn_fullCoupledValue
#print axioms Hilbert16.Separation.fullCoupledValue_exact_defect
#print axioms Hilbert16.Separation.coupled_source_sums_eq_on_overlap
#print axioms Hilbert16.Separation.contDiffOn_fullCoupledRate
#print axioms Hilbert16.Separation.continuousOn_fullCoupledValue_closure
