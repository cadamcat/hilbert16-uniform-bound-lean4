import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
/-! # Original base indices of a finite source formula -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Admission of the exact atom and derivative word of each literal source
term to the original base request. The list retains repeated terms.
Source: 04-calculus.tex:95–109,356–367,407–452. -/
structure FormulaBaseSourceData (B : UniformPacketBounds A E) (i : ι) (sign : Bool)
    (band : Fin m) (terms : List (FormulaSourceTerm C))
    (direction : DefectDirection (n + k)) where
  /-- Each source atom belongs to the original base request.
  Source: 04-calculus.tex:95–109,407–452. -/
  requested : ∀ t ∈ terms, RequestedSourceObject Q sign band t.atom
  /-- Every source subword is an original requested independent word.
  Source: 04-calculus.tex:101–109,356–367,407–452. -/
  word_requested : ∀ t ∈ terms, t.sourceWord ∈ Q.derivatives

namespace FormulaBaseSourceData

variable {B : UniformPacketBounds A E} {i : ι} {sign : Bool} {band : Fin m}
  {terms : List (FormulaSourceTerm C)} {direction : DefectDirection (n + k)}
  (D : FormulaBaseSourceData B i sign band terms direction)

/-- Select the original source decomposition without replacing its atoms,
words, direction, threshold or source enumeration.
Source: 04-calculus.tex:407–452. -/
def decomposition (p : Fin terms.length) :
    SourceDecomposition (E i) sign band terms[p].atom terms[p].sourceWord direction B.threshold :=
  B.sources i sign band terms[p].atom (D.requested _ (List.get_mem terms p))
    terms[p].sourceWord (D.word_requested _ (List.get_mem terms p)) direction

/-- A literal expression-list position paired with the original base source
position. Repeated expression terms remain separate positions.
Source: 04-calculus.tex:407–452. -/
abbrev Index := (p : Fin terms.length) × Fin (D.decomposition p).count

/-- The same original base index supplies the source mechanism, cost,
precision and active set in the output assembly.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–452. -/
def baseIndex (q : D.Index) : PacketSourceIndex B where
  member := i
  sign := sign
  band := band
  atom := terms[q.1].atom
  requested := D.requested _ (List.get_mem terms q.1)
  word := terms[q.1].sourceWord
  word_requested := D.word_requested _ (List.get_mem terms q.1)
  direction := direction
  index := q.2

/-- Multiply the coefficient by that indexed original source value.
No estimate or replacement source is hidden in this definition.
Source: 04-calculus.tex:407–452. -/
def value (factor : Fin terms.length → ℂ → ℂ) (q : D.Index) (z : ℂ) : ℂ :=
  factor q.1 z * (D.baseIndex q).term.value z

end FormulaBaseSourceData

end Hilbert16.ExponentialMonomial
