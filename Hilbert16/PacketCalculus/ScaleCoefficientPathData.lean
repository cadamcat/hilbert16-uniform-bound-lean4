import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.ScaleJetSystemData
/-! # Finite dependent-scale paths of the actual highest-jet coefficients -/

noncomputable section

open Classical

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {m k : ℕ}

/-- Paths in the exact product A^r D. The dependent diagonal starts a path;
a dependent row prepends its node and original coefficient at a strictly later
node. Free rows and structurally zero lower entries contribute no path.
Source: 04-calculus.tex:315–336,356–378. -/
def scaleCoefficientPaths (F : FlagSignature m k) :
    ℕ → Fin m → Fin m → List (ℂ × List (Fin m))
  | 0, i, q => if i ∈ Set.range F.freeNode then []
      else if i = q then [(1, [i])] else []
  | r + 1, i, q => if i ∈ Set.range F.freeNode then []
      else (Finset.univ.filter fun l : Fin m => i < l).toList.flatMap fun l =>
        (scaleCoefficientPaths F r l q).map fun t =>
          ((F.coefficient i l : ℂ) * t.1, i :: t.2)

/-- The literal finite path list of the original finite scale resolvent,
including every original summand and its multiplicity.
Source: 04-calculus.tex:356–378. -/
def scaleBackgroundPaths (F : FlagSignature m k) (i q : Fin m) :
    List (ℂ × List (Fin m)) :=
  (List.range m).flatMap fun r => scaleCoefficientPaths F r i q

/-- Evaluate one coefficient path using only the SAME actual room's scale
values. No highest derivative or separately chosen valuation occurs here.
Source: 04-calculus.tex:315–336,356–378. -/
def CurrentRoom.scaleCoefficientPathValue {Tag : Type} {n : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} (R : CurrentRoom C sign band)
    (x : ComplexSpace (n + k)) (t : ℂ × List (Fin m)) : ℂ :=
  t.1 * (t.2.map fun i => R.scaleValue i x).prod

end Hilbert16.PacketCalculus
