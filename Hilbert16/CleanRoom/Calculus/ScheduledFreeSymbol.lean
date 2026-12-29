import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledLeafRead
import Hilbert16.CleanRoom.Calculus.ScheduledEquationReads
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedRoute
import Hilbert16.CleanRoom.Calculus.ScheduledSolvedWindows
/-! # Mixed terms from free nodes

Only symbols owned strictly before the current band occur in a
mixed term. For a free node such a symbol is a constant on the
zero prefix and vanishes on all other prefixes.
Source: `04-calculus.tex:356–402,561–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m}

theorem freeSymbol_after (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    {l j : Fin m} (free : l ∈ range F.freeNode) (earlier : l < j) (sign : Bool) (β : Space j.val)
    (t : Tag) (x : ComplexSpace (n + k)) (u : List (ComplexDerivativeSlot (n + k))) :
    ‖germJet ((retainedSymbols C D l slot).atlas.raw sign ⟨j.castSucc, β⟩) t x u‖ ≤ 1 := by
  classical
  change ‖germJet ((retainedOwningTail C D l slot).atlas.raw sign ⟨j.castSucc, β⟩) t x u‖ ≤ 1
  rw [retainedOwningTail_free C D l slot free]
  let S := (freeSymbolAtlas_exists C l slot free.choose free.choose_spec).some
  let α : PacketLabel m := ⟨j.castSucc, β⟩
  have other : α ≠ ⟨l.castSucc, 0⟩ := by
    intro h
    exact earlier.ne (Fin.ext (congrArg (fun a : PacketLabel m => a.1.val) h.symm))
  change ‖germJet (S.atlas.raw sign α) t x u‖ ≤ 1
  obtain ⟨r, tag, domain⟩ := S.other_cover sign α other t
  let c := if α.2 = 0 then freeSymbolValue slot free.choose else 0
  have rep : RepresentativeAt (S.atlas.raw sign α) t x :=
    ⟨r, by rw [domain]; exact mem_univ _, tag⟩
  rw [germJet_eq rep]
  have value : (S.atlas.raw sign α).value rep.representative = fun _ => c :=
    funext (S.other_value sign α other rep.representative)
  rw [value]
  by_cases hu : u = []
  · subst u
    change ‖c‖ ≤ 1
    unfold c
    split
    · exact FreeSymbols.norm_freeSymbolValue_le_one _ _
    · simp
  · rw [complexIndependentJet_const u c x hu]
    simp

end Hilbert16.CleanRoom.Route
