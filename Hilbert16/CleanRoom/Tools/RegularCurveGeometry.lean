import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
/-! # Independent coordinate readings of the regular center inverse -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology ContDiff

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

variable {Y W V : Endpoint source}

set_option maxHeartbeats 6000000 in
/-- The regular center and its subsequent selection and reference
adjustment preserve each independent input outside the last
ordinary coordinate, as actual readings of the corresponding
independent coordinates of the new chart. -/
theorem regular_retained_other {p l a : ℕ} {z : Fin Y.n}
    (b : Space a) (u : Space 1)
    (last : z.val+1=Y.n) (dimY : Y.n=a+1) (dimV : V.n=a+1)
    (start : Y.Earlier W) (later : W.Earlier V)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (selected : V.instructions = W.instructions ++ [.select,.adjust]) :
    ∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
      ∃ j : Fin (V.n+V.k), j ≠ Fin.castAdd V.k (Fin.cast dimV.symm (Fin.last a)) ∧
        ∀ x, Y.inputAt V (start.trans later) x i = x j := by
  intro i different
  let place := InputPlace.ofIndex i
  have retained : place.retained a := by
    induction i using Fin.addCases with
    | left j =>
      change (InputPlace.ofIndex (Fin.castAdd Y.k j)).retained a
      rw [InputPlace.ofIndex_left]
      change j.val < a
      have jlt := j.isLt
      by_contra! h
      exact different (congrArg (Fin.castAdd Y.k) (Fin.ext (by omega)))
    | right j => simp [place,InputPlace.ofIndex_right,InputPlace.retained]
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k :=
    (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
  let g : PacketFormula (Y.d+2) (a+1) Y.m Y.k :=
    (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last Y.d).castSucc)
  have suffix : V.instructions.drop Y.instructions.length =
      [.absorb f] ++ Replacement.regular b u 0 g ++ [.select,.adjust] := by
    rw [selected,steps,List.append_assoc,List.append_assoc,List.drop_left]
    simp only [List.append_assoc,f,g]
  have follow : Follows Instruction.keeps (V.instructions.drop Y.instructions.length) place place := by
    rw [suffix,follows_append]
    refine ⟨place,?_,_,rfl,_,rfl,rfl⟩
    rw [follows_append]
    exact ⟨place,(follows_single _ _ _ _).mpr rfl,Replacement.withFresh_keeps b u 0 g _ retained⟩
  obtain ⟨_,_,read⟩ := V.retained_suffixes Y (start.trans later)
  obtain ⟨valid,eq⟩ := read place place follow (InputPlace.valid_index i)
  cases hp : place with
  | ordinary j =>
    have lt : j < V.n := by simpa only [hp,InputPlace.valid] using valid
    have low : j < a := by simpa only [hp,InputPlace.retained] using retained
    let j' := Fin.castAdd V.k (⟨j,lt⟩ : Fin V.n)
    refine ⟨j',?_,fun x => ?_⟩
    · intro h
      have val := congrArg Fin.val h
      change j=a at val
      omega
    · have value := eq x
      have left : place.read (Y.inputAt V (start.trans later) x) = Y.inputAt V (start.trans later) x i :=
        InputPlace.read_index _ i
      rw [left,hp,InputPlace.read,dite_eq_left lt] at value
      exact value
  | free j =>
    have lt : j < V.k := by simpa only [hp,InputPlace.valid] using valid
    let j' := Fin.natAdd V.n (⟨j,lt⟩ : Fin V.k)
    refine ⟨j',?_,fun x => ?_⟩
    · intro h
      have val := congrArg Fin.val h
      change V.n+j=a at val
      omega
    · have value := eq x
      have left : place.read (Y.inputAt V (start.trans later) x) = Y.inputAt V (start.trans later) x i :=
        InputPlace.read_index _ i
      rw [left,hp,InputPlace.read,dite_eq_left lt] at value
      exact value

end Endpoint

/-- Exact independent coordinate readings transport an estimate on
the nontransverse derivative components to the curve of the original
scalar. This applies to the actual implicit graph map because all
other coordinate readings are preserved. -/
theorem curve_remainder_of_reads {M N : ℕ} (f : Space M → Space N)
    (g : ℝ → Space M) (ξ : Fin N) (ζ : Fin M) (q : ℕ)
    (gSmooth : ContDiffAt ℝ q g 0) (fSmooth : ContDiffAt ℝ q (f ∘ g) 0)
    (reads : ∀ i, i ≠ ξ → ∃ j, j ≠ ζ ∧ ∀ x, f x i = x j) :
    ‖iteratedDeriv q (f ∘ g) 0 -
      iteratedDeriv q (f ∘ g) 0 ξ • Pi.single ξ 1‖ ≤
    ‖iteratedDeriv q g 0 - iteratedDeriv q g 0 ζ • Pi.single ζ 1‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  by_cases eq : i=ξ
  · subst i
    change |iteratedDeriv q (f ∘ g) 0 ξ -
      iteratedDeriv q (f ∘ g) 0 ξ * (Pi.single ξ (1:ℝ) : Space N) ξ| ≤ _
    simp
  · obtain ⟨j,ne,read⟩ := reads i eq
    let P : Space N →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let Q : Space M →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have mapped : P ∘ (f ∘ g) = Q ∘ g := funext fun t => read (g t)
    have jet : iteratedDeriv q (f ∘ g) 0 i = iteratedDeriv q g 0 j := by
      change P (iteratedDeriv q (f ∘ g) 0) = Q (iteratedDeriv q g 0)
      rw [← iteratedDeriv_linear_postcomp (f ∘ g) P q fSmooth,
        ← iteratedDeriv_linear_postcomp g Q q gSmooth,mapped]
    change ‖iteratedDeriv q (f ∘ g) 0 i -
      iteratedDeriv q (f ∘ g) 0 ξ * (Pi.single ξ (1:ℝ) : Space N) i‖ ≤ _
    rw [Pi.single_eq_of_ne eq,mul_zero,sub_zero,jet]
    have h := norm_le_pi_norm (iteratedDeriv q g 0 - iteratedDeriv q g 0 ζ • Pi.single ζ 1) j
    change ‖iteratedDeriv q g 0 j - iteratedDeriv q g 0 ζ *
      (Pi.single ζ (1:ℝ) : Space M) j‖ ≤ _ at h
    rwa [Pi.single_eq_of_ne ne,mul_zero,sub_zero] at h

#print axioms Endpoint.regular_retained_other
#print axioms curve_remainder_of_reads

end Hilbert16.CleanRoom
