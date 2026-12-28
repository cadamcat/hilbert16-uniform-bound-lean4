import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RegularWidthCut
import Hilbert16.CleanRoom.Tools.RetestCollectedExponents
import Hilbert16.FlagSequences.ExponentTransport
/-! # The named monomials of a retained history

The initial selection leaves the table empty, and each actual
formula store updates the same slot with the zero-extended exponent.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V : Endpoint source} {p : Retention U V}

/-- The selected retained step updates the same named slot with the
raised value. Nonstores leave both tables untouched. -/
theorem Retention.step.remembered {i j : Instruction} (h : p.step i j) (count : U.d = V.d)
    {old : ℕ → Option (Space U.m)} {new : ℕ → Option (Space V.m)}
    (aligned : ∀ a, new a = (old a).map (extendScaleCoefficient p.node)) :
    ∀ a, Factors.remember new j a = (Factors.remember old i a).map (extendScaleCoefficient p.node) := by
  rcases h with ⟨f,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · intro a
    unfold Retention.raise
    have slot (i : Fin (U.d+1)) : (p.slot i).val = i.val := by
      rw [p.slot_eq_cast count,Fin.val_cast]
    simp only [Factors.remember,Fin.cast_refl,Function.comp_id]
    change Function.update new (V.d+1)
      (((f.map p.slot p.ordinary p.free (extendScaleCoefficient p.node)).map id id id id).pureExponent new) a =
      (Function.update old (U.d+1) ((f.map id id id id).pureExponent old) a).map (extendScaleCoefficient p.node)
    have read := PacketFormula.pureExponent_retest p.slot p.ordinary p.free p.node f
      (fun j => by rw [slot]; exact aligned j.val)
    rw [PacketFormula.map_identity,PacketFormula.map_identity,read,← count]
    by_cases eq : a = U.d+1
    · subst a
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne eq,Function.update_of_ne eq]
      exact aligned a
  all_goals exact aligned

#print axioms Retention.step.remembered

end Hilbert16.CleanRoom
