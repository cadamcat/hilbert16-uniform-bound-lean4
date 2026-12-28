import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Zero-section pullback of an ordinary packet core

The lower-dimensional core keeps the old free domain, the old primitive
lifts, and the old raw child sets. Every lifted function is the linear
pullback along the zero section, and every formal coefficient is the
ordinary-germ pullback.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

theorem sectionInputMap_ordinary (n k : ℕ) (x : Space (n + k)) (j : Fin (n + 1)) :
    sectionInputMap (n := n) (k := k) x (Fin.castAdd k j) =
      ordinaryZeroSection n (fun i => x (Fin.castAdd k i)) j := by
  rw [sectionInputMap_apply, ordinaryZeroSection_apply]
  simp [sectionInputPoint, sourceBlock, Fin.append, Fin.snoc]

theorem sectionInputMap_free (n k : ℕ) (x : Space (n + k)) (j : Fin k) :
    sectionInputMap (n := n) (k := k) x (Fin.natAdd (n + 1) j) =
      x (Fin.natAdd n j) := by
  rw [sectionInputMap_apply, sectionInputPoint, Fin.append_right]
  rfl

theorem complexZeroSection_free (n k : ℕ) (x : ComplexSpace (n + k)) (j : Fin k) :
    complexZeroSection n k x (Fin.natAdd (n + 1) j) = x (Fin.natAdd n j) := by
  rw [complexZeroSection_apply]
  exact Fin.append_right _ _ j

theorem zeroSection_central_contains (C : PacketCore Tag F (n + 1) 0)
    (x : Space (n + k)) (_hx : sectionInputMap (n := n) (k := k) x ∈ C.realDomain)
    (r : C.central.Representative)
    (hc : (fun j => ((sectionInputMap (n := n) (k := k) x) j : ℂ)) ∈ C.central.domain r) :
    (fun j => (x j : ℂ)) ∈ ((pullbackAtlas C.toPacketAtlas).central).domain r := by
  simp only [pullbackAtlas_central, LiftedFunction.linearPullback, mem_preimage]
  rw [complexZeroSection_sectionInput (n := n) (k := k) x]
  exact hc

theorem zeroSection_raw_contains (C : PacketCore Tag F (n + 1) 0) (sign : Bool)
    (x : Space (n + k)) (_hx : sectionInputMap (n := n) (k := k) x ∈ C.realDomain)
    (r : (C.raw sign (PacketLabel.root m)).Representative)
    (hc : (fun j => ((sectionInputMap (n := n) (k := k) x) j : ℂ)) ∈
      (C.raw sign (PacketLabel.root m)).domain r) :
    (fun j => (x j : ℂ)) ∈
      ((pullbackAtlas C.toPacketAtlas).raw sign (PacketLabel.root m)).domain r := by
  simp only [pullbackAtlas_raw, LiftedFunction.linearPullback, mem_preimage]
  rw [complexZeroSection_sectionInput (n := n) (k := k) x]
  exact hc

theorem zeroSection_pulled_contains {g : LiftedFunction Tag ((n + 1) + k)}
    (x : Space (n + k)) (r : g.Representative)
    (hc : (fun j => ((sectionInputMap (n := n) (k := k) x) j : ℂ)) ∈ g.domain r) :
    (fun j => (x j : ℂ)) ∈ (g.linearPullback (complexZeroSection n k)).domain r := by
  simp only [LiftedFunction.linearPullback, mem_preimage]
  rw [complexZeroSection_sectionInput (n := n) (k := k) x]
  exact hc

/-- The section preimage of the interior of a domain at the base germ point is a neighbourhood of
the section germ point.
Source: 04-calculus.tex:46–50 (an ordinary box lies with positive distance in its domains). -/
theorem complexOrdinarySection_preimage_interior_mem_nhds {U : Set (ComplexSpace (n + 1))}
    (hU : U ∈ 𝓝 (fun j => ((0 : Space (n + 1)) j : ℂ))) :
    complexOrdinarySection n ⁻¹' interior U ∈ 𝓝 (fun j => ((0 : Space n) j : ℂ)) := by
  have hzero : complexOrdinarySection n (fun j => ((0 : Space n) j : ℂ)) =
      fun j => ((0 : Space (n + 1)) j : ℂ) := by
    rw [complexOrdinarySection_ofReal, map_zero]
  refine (complexOrdinarySection n).continuous.continuousAt.preimage_mem_nhds ?_
  rw [hzero]
  exact interior_mem_nhds.mpr hU

/-- The packet core of the zero section. The ordinary domains that an item uses beyond its own
coefficient domains are the section preimages of the interiors of the base core's domains of the
same item: a section room whose closure lies there has its section image with positive distance
inside the base domains.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
def pullbackCore (C : PacketCore Tag F (n + 1) 0) : PacketCore Tag F n 0 where
  toPacketAtlas := pullbackAtlas C.toPacketAtlas
  PrimitiveLift := C.PrimitiveLift
  primitiveLift := C.primitiveLift
  backgroundAtlas l := pullbackAtlas (C.backgroundAtlas l)
  background_positive := fun l => pullbackTree_positive (C.background_positive l)
  background_nonnegative_children := fun l sign j a ha =>
    C.background_nonnegative_children l sign j a ha
  background sign j l := (C.background sign j l).linearPullback (complexZeroSection n k)
  background_raw_identity := by
    intro sign j l
    rw [pullbackAtlas_raw]
    exact congrArg (LiftedFunction.linearPullback (complexZeroSection n k))
      (C.background_raw_identity sign j l)
  background_independent := by
    intro sign j l
    exact linearPullback_independent _ _ _ (C.background_independent sign j l)
  logarithm sign j l := (C.logarithm sign j l).linearPullback (complexZeroSection n k)
  flag_identity := by
    intro sign j lift x L B
    let Lold : ∀ i,
        RepresentativeAt (C.logarithm sign j i) lift (complexZeroSection n k x) := fun i => {
      representative := (L i).representative
      contains := (L i).contains
      same_lift := (L i).same_lift
    }
    let Bold : ∀ i,
        RepresentativeAt (C.background sign j i) lift (complexZeroSection n k x) := fun i => {
      representative := (B i).representative
      contains := (B i).contains
      same_lift := (B i).same_lift
    }
    obtain ⟨hfree, hdep⟩ :=
      C.flag_identity sign j lift (complexZeroSection n k x) Lold Bold
    refine ⟨?_, ?_⟩
    · intro l
      have hval : (L (F.freeNode l)).value = (Lold (F.freeNode l)).value := by
        simp [Lold, RepresentativeAt.value, LiftedFunction.linearPullback]
      rw [hval, hfree, complexZeroSection_free]
    · intro i hi
      have hL : (L i).value = (Lold i).value := by
        simp [Lold, RepresentativeAt.value, LiftedFunction.linearPullback]
      have hB : (B i).value = (Bold i).value := by
        simp [Bold, RepresentativeAt.value, LiftedFunction.linearPullback]
      have hsum : ∑ l, (F.coefficient i l : ℂ) * Complex.exp (L l).value =
          ∑ l, (F.coefficient i l : ℂ) * Complex.exp (Lold l).value := by
        refine Finset.sum_congr rfl ?_
        intro l _
        have hLi : (L l).value = (Lold l).value := by
          simp [Lold, RepresentativeAt.value, LiftedFunction.linearPullback]
        rw [hLi]
      rw [hL, hB, hdep i hi, hsum]
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := sectionInputMap (n := n) (k := k) ⁻¹' C.realDomain
  realDomain_open := C.realDomain_open.preimage (sectionInputMap (n := n) (k := k)).continuous
  ordinaryDomain := ordinaryZeroSection n ⁻¹' C.ordinaryDomain
  ordinaryDomain_open := C.ordinaryDomain_open.preimage (ordinaryZeroSection n).continuous
  ordinary_contains := by
    show ordinaryZeroSection n 0 ∈ C.ordinaryDomain
    rw [ordinaryZeroSection_zero]
    exact C.ordinary_contains
  freeDomain := C.freeDomain
  freeDomain_open := C.freeDomain_open
  real_domain_product := by
    intro x
    constructor
    · intro hx
      have hmem := (C.real_domain_product (sectionInputMap (n := n) (k := k) x)).mp hx
      refine ⟨?_, ?_⟩
      · change ordinaryZeroSection n (fun j => x (Fin.castAdd k j)) ∈ C.ordinaryDomain
        rw [show ordinaryZeroSection n (fun j => x (Fin.castAdd k j)) =
            fun j => sectionInputMap (n := n) (k := k) x (Fin.castAdd k j) from ?_]
        · exact hmem.1
        · funext j
          exact (sectionInputMap_ordinary n k x j).symm
      · have hfree : (fun j => sectionInputMap (n := n) (k := k) x (Fin.natAdd (n + 1) j)) ∈
            C.freeDomain := hmem.2
        rw [show (fun j => x (Fin.natAdd n j)) =
            fun j => sectionInputMap (n := n) (k := k) x (Fin.natAdd (n + 1) j) from ?_]
        · exact hfree
        · funext j
          exact (sectionInputMap_free n k x j).symm
    · intro hx
      apply (C.real_domain_product (sectionInputMap (n := n) (k := k) x)).mpr
      refine ⟨?_, ?_⟩
      · have hord : ordinaryZeroSection n (fun j => x (Fin.castAdd k j)) ∈ C.ordinaryDomain := hx.1
        rw [show (fun j => sectionInputMap (n := n) (k := k) x (Fin.castAdd k j)) =
            ordinaryZeroSection n (fun i => x (Fin.castAdd k i)) from ?_]
        · exact hord
        · funext j
          exact sectionInputMap_ordinary n k x j
      · have hfree : (fun j => x (Fin.natAdd n j)) ∈ C.freeDomain := hx.2
        rw [show (fun j => sectionInputMap (n := n) (k := k) x (Fin.natAdd (n + 1) j)) =
            fun j => x (Fin.natAdd n j) from ?_]
        · exact hfree
        · funext j
          exact sectionInputMap_free n k x j
  realLift x := C.realLift (sectionInputMap (n := n) (k := k) x)
  realLift_locally_fixed := by
    intro x hx
    obtain ⟨U, hU, hxU, hfix⟩ :=
      C.realLift_locally_fixed (sectionInputMap (n := n) (k := k) x) hx
    refine ⟨sectionInputMap (n := n) (k := k) ⁻¹' U,
      hU.preimage (sectionInputMap (n := n) (k := k)).continuous, hxU, ?_⟩
    intro y hy
    have hyC := hfix (sectionInputMap (n := n) (k := k) y) hy
    exact ⟨hyC.1, hyC.2⟩
  realCentral := fun x hx => {
    representative := (C.realCentral (sectionInputMap (n := n) (k := k) x) hx).representative
    contains := zeroSection_central_contains C x hx _
      (C.realCentral (sectionInputMap (n := n) (k := k) x) hx).contains
    same_lift := (C.realCentral (sectionInputMap (n := n) (k := k) x) hx).same_lift
  }
  realRawRoot := fun sign x hx => ⟨{
    representative :=
      (Classical.choice (C.realRawRoot sign (sectionInputMap (n := n) (k := k) x) hx)).representative
    contains := zeroSection_raw_contains C sign x hx _
      (Classical.choice (C.realRawRoot sign (sectionInputMap (n := n) (k := k) x) hx)).contains
    same_lift :=
      (Classical.choice (C.realRawRoot sign (sectionInputMap (n := n) (k := k) x) hx)).same_lift
  }⟩
  realFunction x := C.realFunction (sectionInputMap (n := n) (k := k) x)
  realFunction_analytic :=
    C.realFunction_analytic.comp
      ((sectionInputMap (n := n) (k := k)).analyticOnNhd _)
      (Set.mapsTo_preimage (sectionInputMap (n := n) (k := k)) C.realDomain)
  realFunction_identity := by
    intro x hx
    simp only [RepresentativeAt.value, LiftedFunction.linearPullback, pullbackAtlas_central]
    rw [complexZeroSection_sectionInput (n := n) (k := k) x]
    simpa [RepresentativeAt.value] using
      C.realFunction_identity (sectionInputMap (n := n) (k := k) x) hx
  realLogarithm := fun x hx i => {
    representative :=
      (C.realLogarithm (sectionInputMap (n := n) (k := k) x) hx i).representative
    contains := zeroSection_pulled_contains x _
      (C.realLogarithm (sectionInputMap (n := n) (k := k) x) hx i).contains
    same_lift := (C.realLogarithm (sectionInputMap (n := n) (k := k) x) hx i).same_lift
  }
  realBackground := fun x hx i => {
    representative :=
      (C.realBackground (sectionInputMap (n := n) (k := k) x) hx i).representative
    contains := zeroSection_pulled_contains x _
      (C.realBackground (sectionInputMap (n := n) (k := k) x) hx i).contains
    same_lift := (C.realBackground (sectionInputMap (n := n) (k := k) x) hx i).same_lift
  }
  realScaleFunction x := C.realScaleFunction (sectionInputMap (n := n) (k := k) x)
  realScale_analytic :=
    C.realScale_analytic.comp
      ((sectionInputMap (n := n) (k := k)).analyticOnNhd _)
      (Set.mapsTo_preimage (sectionInputMap (n := n) (k := k)) C.realDomain)
  realScale_identity := by
    intro x hx i
    rw [C.realScale_identity (sectionInputMap (n := n) (k := k) x) hx i]
    congr 1
    apply congrArg Complex.re
    simp only [RepresentativeAt.value, LiftedFunction.linearPullback]
    rw [complexZeroSection_sectionInput (n := n) (k := k) x]
  realBackgroundFunction x :=
    C.realBackgroundFunction (sectionInputMap (n := n) (k := k) x)
  realBackground_analytic :=
    C.realBackground_analytic.comp
      ((sectionInputMap (n := n) (k := k)).analyticOnNhd _)
      (Set.mapsTo_preimage (sectionInputMap (n := n) (k := k)) C.realDomain)
  realBackground_identity := by
    intro x hx i
    have h := C.realBackground_identity (sectionInputMap (n := n) (k := k) x) hx i
    simp only [RepresentativeAt.value, LiftedFunction.linearPullback] at h ⊢
    rw [complexZeroSection_sectionInput (n := n) (k := k) x]
    exact h
  real_logarithm_values := by
    intro x hx i
    have him := C.real_logarithm_values (sectionInputMap (n := n) (k := k) x) hx i
    simp only [RepresentativeAt.value, LiftedFunction.linearPullback] at him ⊢
    rw [complexZeroSection_sectionInput (n := n) (k := k) x]
    exact him
  real_background_values := by
    intro x hx i
    have him := C.real_background_values (sectionInputMap (n := n) (k := k) x) hx i
    simp only [RepresentativeAt.value, LiftedFunction.linearPullback] at him ⊢
    rw [complexZeroSection_sectionInput (n := n) (k := k) x]
    exact him
  real_background_bounded := by
    obtain ⟨M, hM, hbound⟩ := C.real_background_bounded
    refine ⟨M, hM, ?_⟩
    intro x hx i
    have h := hbound (sectionInputMap (n := n) (k := k) x) hx i
    simp only [RepresentativeAt.value, LiftedFunction.linearPullback] at h ⊢
    rw [complexZeroSection_sectionInput (n := n) (k := k) x]
    exact h
  Cutoff := C.Cutoff
  cutoff c := (C.cutoff c).linearPullback (complexZeroSection n k)
  cutoff_real := by
    intro c r x hx
    simpa [LiftedFunction.linearPullback] using C.cutoff_real c r (complexZeroSection n k x) hx
  transitionDomains t :=
    (C.transitionDomains t).map fun U => complexOrdinarySection n ⁻¹' interior U
  labelDomains x :=
    (C.labelDomains x).map fun U => complexOrdinarySection n ⁻¹' interior U
  useDomains u :=
    (C.useDomains u).map fun U => complexOrdinarySection n ⁻¹' interior U
  transitionDomains_nhds t V hV := by
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
    exact complexOrdinarySection_preimage_interior_mem_nhds (C.transitionDomains_nhds t U hU)
  labelDomains_nhds x V hV := by
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
    exact complexOrdinarySection_preimage_interior_mem_nhds (C.labelDomains_nhds x U hU)
  useDomains_nhds u V hV := by
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
    exact complexOrdinarySection_preimage_interior_mem_nhds (C.useDomains_nhds u U hU)
  transitionDomains_open t V hV := by
    obtain ⟨U, -, rfl⟩ := List.mem_map.mp hV
    exact isOpen_interior.preimage (complexOrdinarySection n).continuous
  labelDomains_open x V hV := by
    obtain ⟨U, -, rfl⟩ := List.mem_map.mp hV
    exact isOpen_interior.preimage (complexOrdinarySection n).continuous
  useDomains_open u V hV := by
    obtain ⟨U, -, rfl⟩ := List.mem_map.mp hV
    exact isOpen_interior.preimage (complexOrdinarySection n).continuous
  transitionDomains_budget t B V hB hV := by
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
    exact List.mem_map_of_mem (C.transitionDomains_budget t B U hB hU)

theorem pullbackCore_transitionDomains (C : PacketCore Tag F (n + 1) 0)
    (t : TransitionRequest m) :
    (pullbackCore C).transitionDomains t =
      (C.transitionDomains t).map fun U => complexOrdinarySection n ⁻¹' interior U :=
  rfl

theorem pullbackCore_labelDomains (C : PacketCore Tag F (n + 1) 0) (x : Bool × PacketLabel m) :
    (pullbackCore C).labelDomains x =
      (C.labelDomains x).map fun U => complexOrdinarySection n ⁻¹' interior U :=
  rfl

theorem pullbackCore_useDomains (C : PacketCore Tag F (n + 1) 0) (u : PacketDomainUse m) :
    (pullbackCore C).useDomains u =
      (C.useDomains u).map fun U => complexOrdinarySection n ⁻¹' interior U :=
  rfl

theorem pullbackCore_freeDomain (C : PacketCore Tag F (n + 1) 0) :
    (pullbackCore C).freeDomain = C.freeDomain := rfl

theorem pullbackCore_realDomain (C : PacketCore Tag F (n + 1) 0) :
    (pullbackCore C).realDomain =
      sectionInputMap (n := n) (k := k) ⁻¹' C.realDomain := rfl

theorem pullbackCore_coeff (C : PacketCore Tag F (n + 1) 0) (sign : Bool)
    (ν : Retest.FlagExponent m) :
    ((pullbackCore C).tree.array sign).coeff ν =
      ComplexOrdinaryGerm.pullback (ordinaryZeroSection n)
        ((ordinaryZeroSection n).analyticAt 0) (ordinaryZeroSection_zero n)
        ((C.tree.array sign).coeff ν) :=
  pullbackTree_coeff C.tree sign ν

#print axioms sectionInputMap_ordinary
#print axioms sectionInputMap_free
#print axioms complexZeroSection_free
#print axioms pullbackCore
#print axioms pullbackCore_coeff
#print axioms complexOrdinarySection_preimage_interior_mem_nhds

end Hilbert16.OrdinaryProducers
