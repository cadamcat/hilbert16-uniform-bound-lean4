import Hilbert16.CleanRoom.Calculus.LeadingTargets
/-! # Formal uniqueness of a real zero packet on its actual room -/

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

end Hilbert16.CleanRoom
