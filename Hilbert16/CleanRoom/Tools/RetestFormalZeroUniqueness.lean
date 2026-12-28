import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.EliminationCharts.FinitePacketRequestProof
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Formal uniqueness of a real zero packet on its actual room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Retest
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Actual ordinary probes at any fixed real input near the germ point
can be read at a prescribed ordinary room while retaining their exact
free scales and all selected determinations. -/
theorem PacketData.constantOrdinaryTargets (D : PacketData C) (R : PacketRequest m n k b) :
    ∃ U : Set (Space n), IsOpen U ∧ b ∈ U ∧ ∀ t ∈ U,
      ∃ T : PacketTargets C R, ∀ q j, T.point q (Fin.castAdd k j) = t j := by
  let K := closure R.ordinary.smaller
  have Kcompact : IsCompact K := R.ordinary.compact_closure
  have Knbhd : K ∈ 𝓝 (fun j => (b j : ℂ)) :=
    mem_of_superset (R.ordinary.smaller_open.mem_nhds R.ordinary.contains_germ) subset_closure
  let R₀ : PacketRequest m n k b := {R with retainedJoins := ∅}
  obtain ⟨U,opened,base,produce⟩ :=
    D.uniform_forward_anchors.forward_families.probes K Kcompact Knbhd D.regime 0
      (fun i => Fin.elim0 i) R₀ rfl
  have continuousInput : Continuous (fun t : Space n => fun j => (t j : ℂ)) := by
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.comp (continuous_apply j)
  let W : Set (Space n) := (fun t : Space n => fun j => (t j : ℂ)) ⁻¹' R.ordinary.smaller
  refine ⟨U ∩ W,opened.inter (R.ordinary.smaller_open.preimage continuousInput),
    ⟨base,R.ordinary.contains_germ⟩,?_⟩
  intro t ht
  have constraint : OrdinaryConstraint b (p := 0) (fun i => Fin.elim0 i) (fun j => (t j : ℂ)) :=
    fun i => Fin.elim0 i
  obtain ⟨R₁,R₂,S,T,lead,_,_,_,_,_,_,_,_,ordinary,_,_,_,_,_,_,_,_⟩ := produce t ht.1 constraint
  let T' : PacketTargets C R :=
    { firstBand := T.firstBand
      firstBand_zero := T.firstBand_zero
      point := T.point
      point_admissible := T.point_admissible
      lift := T.lift
      lift_real := T.lift_real
      central := T.central
      logarithm := T.logarithm
      background := T.background
      logarithm_real := T.logarithm_real
      background_real := T.background_real
      ordinary_range := fun q => by
        change (fun j => (T.point q (Fin.castAdd k j) : ℂ)) ∈ R.ordinary.smaller
        have same : (fun j => (T.point q (Fin.castAdd k j) : ℂ)) = fun j => (t j : ℂ) := by
          funext j
          rw [ordinary q j]
        rw [same]
        exact ht.2
      flag := T.flag
      flag_saturated := T.flag_saturated
      flag_scale := T.flag_scale
      flag_background := T.flag_background }
  exact ⟨T',ordinary⟩

/-- A packet with zero actual values on its real room cannot have a
nonzero leading ordinary germ. The probes vary the ordinary input on an
open neighborhood, so this is equality of germs and of full arrays. -/
theorem PacketData.formalZero_of_realZero_of_leading (D : PacketData C)
    (leading : ¬ C.tree.array.IsZero → LeadingSeparation C)
    (zero : ∀ x ∈ C.realDomain, C.realFunction x = 0) : C.tree.array.IsZero := by
  classical
  by_contra nonzero
  obtain ⟨ν,nonzeroLeaf,first,matched,limits⟩ := leading nonzero
  obtain ⟨R⟩ := Hilbert16.EliminationCharts.packet_request_nonempty_proof m n k b
  obtain ⟨R',refines,domain,limit⟩ := limits R
  obtain ⟨U,opened,base,targets⟩ := PacketData.constantOrdinaryTargets D R'
  have vanishes : ∀ t ∈ U, (C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ)) = 0 := by
    intro t ht
    obtain ⟨T,ordinary⟩ := targets t ht
    have actual (q : ℕ) : T.actualValue q = 0 := by
      change (T.central q).value = 0
      rw [RepresentativeAt.value_eq_of_eq (T.central q) (C.realCentral _ (T.point_admissible q)) (T.lift_real q) rfl,
        C.realFunction_identity]
      exact zero _ (T.point_admissible q)
    have coefficient (q : ℕ) : T.coefficientValue ν q =
        (C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ)) := by
      unfold PacketTargets.coefficientValue
      congr 1
      funext j
      rw [ordinary q j]
    have normzero (q : ℕ) : T.normalizedValue ν q = 0 := by
      simp [PacketTargets.normalizedValue,actual q]
    have convergence := limit T
    have eq : (fun q => T.normalizedValue ν q - T.coefficientValue ν q) =
        fun _ => -(C.coefficient true (exponentCoordinates m ν)).value (fun j => (t j : ℂ)) := by
      funext q
      rw [normzero q,coefficient q,zero_sub]
    rw [eq] at convergence
    have valueZero := tendsto_nhds_unique tendsto_const_nhds convergence
    exact neg_eq_zero.mp valueZero
  have trueZero : (C.tree.array true).coeff ν = 0 := by
    apply Subtype.ext
    rw [← exponentOfCoordinates_coordinates m ν, ← (C.coefficient true (exponentCoordinates m ν)).coefficient_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [opened.mem_nhds base] with x hx
    exact vanishes x hx
  obtain ⟨sign,nonzeroCoeff⟩ := nonzeroLeaf
  cases sign with
  | true => exact nonzeroCoeff trueZero
  | false => exact nonzeroCoeff (matched.symm.trans trueZero)

/-- A real-zero packet has a zero complete signed coefficient array. -/
theorem PacketData.formalZero_of_realZero (D : PacketData C)
    (zero : ∀ x ∈ C.realDomain, C.realFunction x = 0) : C.tree.array.IsZero :=
  PacketData.formalZero_of_realZero_of_leading D (realLeadingSeparation D) zero

#print axioms PacketData.constantOrdinaryTargets
#print axioms PacketData.formalZero_of_realZero

end Hilbert16.CleanRoom
