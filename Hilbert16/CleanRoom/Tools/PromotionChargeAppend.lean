import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The combined charges of the physical prefix and the lifted calculation

The structural prefix precedes the ordinary replay on the same
augmented flag. The final hits read the same scales at their images
in both starting charts. A power comparison of the two controlling
widths therefore combines the charges on the original physical scale.
Source: `05-elimination.tex:264–281,419–423,452–462,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Factors

variable {m M k K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}

/-- The suffix sees exactly the instructions of its actual initial chart. -/
theorem inventory_concat (ps : List Instruction) (xs ys : List (Change m k)) :
    inventory F ps (xs ++ ys) = inventory F ps xs ++ inventory F
      (ps ++ xs.flatMap Change.instructions) ys := by
  induction xs generalizing ps with
  | nil => simp [inventory]
  | cons c cs ih => simp only [List.cons_append,inventory,List.flatMap_cons,ih,List.append_assoc]

/-- The flag counts in the common chronological list are reindexed
without changing any of its charged exponents. -/
theorem inventory_cast (hm : m = M) (hk : k = K) (frame : HEq F G)
    (ps : List Instruction) (cs : List (Change M K)) :
    inventory F ps (cs.map (Change.cast hm.symm hk.symm)) =
      (inventory G ps cs).map (fun γ => γ ∘ Fin.cast hm) := by
  subst M K
  obtain rfl := eq_of_heq frame
  have castId : Change.cast (rfl : m = m) (rfl : k = k) = id := funext fun _ => rfl
  have expId : (fun γ : Space m => γ ∘ Fin.cast rfl) = id := funext fun _ => rfl
  rw [castId,expId,List.map_id,List.map_id]

end Factors

private theorem frame_signature_heq {m M k K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
    (h : (⟨m,k,F⟩ : Σ (a : ℕ) (b : ℕ), FlagSignature a b) = ⟨M,K,G⟩) : HEq F G := by
  cases h
  rfl

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I₀ I E : Endpoint source} (G : Segment X I₀ I) (V : Segment U I E)

/-- Combining the prefix charges with those of the actual lifted
suffix needs only a power comparison at the completed hits. -/
theorem charges_prepend_physical (η ρ : ℕ → ℝ) (N : ℕ)
    (pos : ∀ᶠ a in atTop, 0 < (G.extend V.suffix).hitScale η a)
    (small : ∀ᶠ a in atTop, ((G.extend V.suffix).hitScale η a)^N ≤ V.hitScale ρ a)
    (prefixPaid : ∀ γ ∈ Factors.inventory I₀.F I₀.instructions G.changes,
      Factors.moderate γ (fun a => I₀.field.scale ((G.extend V.suffix).atStart (E.anchors.point a)))
        ((G.extend V.suffix).hitScale η))
    (lifted : V.chargesAtHits ρ) : (G.extend V.suffix).chargesAtHits η := by
  let C := G.extend V.suffix
  have frame : I₀.frame = I.frame := by rw [← I₀.first_frame,G.earlier.first_eq_RestrictionAncestorFields,I.first_frame]
  have flag : HEq I₀.F I.F := frame_signature_heq frame
  intro γ member
  change γ ∈ Factors.inventory I₀.F I₀.instructions C.changes at member
  rw [G.extend_changes,Factors.inventory_concat,G.expands] at member
  change γ ∈ Factors.inventory I₀.F I₀.instructions G.changes ++
    Factors.inventory I₀.F I.instructions (V.changes.map (Change.cast G.sameFlag.symm G.sameFree.symm)) at member
  rcases List.mem_append.mp member with early | later
  · exact prefixPaid γ early
  rw [Factors.inventory_cast G.sameFlag G.sameFree flag] at later
  obtain ⟨ν,hν,rfl⟩ := List.mem_map.mp later
  obtain ⟨p,hp⟩ := lifted ν hν
  have mono (a : ℕ) : monomialValue I₀.field (ν ∘ Fin.cast G.sameFlag) (C.atStart (E.anchors.point a)) =
      monomialValue I.field ν (V.atStart (E.anchors.point a)) := by
    have read := G.earlier.read_monomial G.sameFlag.symm ν (V.atStart (E.anchors.point a))
      (V.earlier.inside _ (E.anchors.admissible a))
    calc
      _ = monomialValue I₀.field (ν ∘ Fin.cast G.sameFlag)
          (G.atStart (V.atStart (E.anchors.point a))) :=
        congrArg (monomialValue I₀.field (ν ∘ Fin.cast G.sameFlag))
          (congrFun (G.extend_atStart V.suffix) (E.anchors.point a))
      _ = _ := read
  refine ⟨N*p,?_⟩
  filter_upwards [pos,small,hp] with a hpos hsmall hpay
  have pow := pow_le_pow_left₀ (pow_pos hpos N).le hsmall p
  rw [← pow_mul] at pow
  change V.hitScale ρ a^p ≤ monomialValue I.field ν (V.atStart (E.anchors.point a)) ∧
    V.hitScale ρ a^p ≤ (monomialValue I.field ν (V.atStart (E.anchors.point a)))⁻¹ at hpay
  change C.hitScale η a^(N*p) ≤ monomialValue I₀.field (ν ∘ Fin.cast G.sameFlag) (C.atStart (E.anchors.point a)) ∧
    C.hitScale η a^(N*p) ≤ (monomialValue I₀.field (ν ∘ Fin.cast G.sameFlag) (C.atStart (E.anchors.point a)))⁻¹
  rw [mono]
  exact ⟨pow.trans hpay.1,pow.trans hpay.2⟩

#print axioms Factors.inventory_concat
#print axioms Factors.inventory_cast
#print axioms charges_prepend_physical

end Segment
end Hilbert16.CleanRoom
