import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtlasDomains
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-!
# Retesting the chart before a new ordinary substitution

Start with the refined primitive determinations, and retain every
operation in order. Added bounded residuals can be centered at their
limits and placed before the old ordinary coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The starting point of the chronological list. -/
def Endpoint.first (E : Endpoint source) : Endpoint source :=
  match E.path with
  | [] => E
  | p :: _ => p.before

/-- Quantification over completed histories. The slot family is the
output index of the witness. Source: `05-elimination.tex:48–58`. -/
def Reached (source : RootCertificate P A) (goal : Endpoint source → Prop) : Prop :=
  ∃ (T' : Type) (m' k' n' d : ℕ) (F' : FlagSignature m' k') (b' : Space n')
    (Y : Fin (d + 1) → RealPacketField T' F' n' b') (B : PacketRegimeWitness (Y 0).core)
    (H : StageHistory source Y B), goal H.endpoint

theorem Endpoint.reached (E : Endpoint source) (goal : Endpoint source → Prop) (h : goal E) :
    Reached source goal :=
  ⟨E.Tag, E.m, E.k, E.n, E.d, E.F, E.b, E.slots, E.anchors, E.history, h⟩

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)

/-- Every fixed old expression re-evaluates on the new chart. Its
ordinary derivatives have the same germs there because the equality
is local on independent inputs. Source: `04-calculus.tex:1121–1135`. -/
def Formulas : Prop :=
  ∀ f, Stage.wellFormed E.slots E.anchors f →
    Stage.wellFormed D.slots D.anchors (p.raise f) ∧
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
      D.history.value (p.raise f) x = E.history.value f (p.project x)

/-- Retest the two starting expressions on the common real regime.
The same passive insertion retains the marked real formula and signed
terminal arrays before the ordinary operations are replayed.
Source: `04-calculus.tex:1107–1117,1121–1136`. -/
def Primitive (sub : ℕ → ℕ) : Prop :=
  E.path = [] ∧ D.path = [] ∧ p.Passive ∧ p.SameStage sub ∧
  ∃ erase : Fin (E.m+1) → D.Tag → E.Tag,
    (∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      erase 0 (D.field.core.realLift x) = E.field.core.realLift (p.project x)) ∧
    p.pair erase

/-- The primitive match has not stored another name. -/
theorem Primitive.count {p : Retention E D} {sub : ℕ → ℕ} (h : p.Primitive sub) : E.d=D.d := by
  rw [← E.scalarStores,← D.scalarStores,h.1,h.2.1]
  rfl

#print axioms Primitive.count

/-- The selected starting expressions use a common erasure. -/
theorem Primitive.occurrences {p : Retention E D} {sub : ℕ → ℕ} (h : p.Primitive sub) :
    ∃ erase : Fin (E.m+1) → D.Tag → E.Tag, p.pair erase := by
  obtain ⟨_, _, _, _, erase, _, compare⟩ := h
  exact ⟨erase, compare⟩

/-- The erasure of the starting expressions also identifies their
real marks on the common projected room. -/
theorem Primitive.erased {p : Retention E D} {sub : ℕ → ℕ} (h : p.Primitive sub) :
    ∃ erase : Fin (E.m+1) → D.Tag → E.Tag,
      p.pair erase ∧
      (∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
        erase 0 (D.field.core.realLift x) = E.field.core.realLift (p.project x)) := by
  obtain ⟨_, _, _, _, erase, real, pair⟩ := h
  exact ⟨erase, pair, real⟩

#print axioms Primitive.erased
#print axioms Primitive.occurrences

theorem SameStage.formulas {sub : ℕ → ℕ} (h : p.SameStage sub) : p.Formulas :=
  fun f old => ⟨h.admissible f old, h.values f⟩

/-- The selected primitive chart must still contain the original
anchors being retested. The common clock fixes all the original
free coordinates. A later adjustment of an added residual is
compared at its own position in the chronological list.
Source: `04-calculus.tex:1109–1137`, `05-elimination.tex:43–48,
138–155,254–269,387–400`. -/
def Matched {E J : Endpoint source} (g : Retention E.first J) (s : ℕ → ℕ) : Prop :=
  g.Primitive s ∧ ∃ (u v : ℕ → ℕ), StrictMono u ∧ StrictMono v ∧
    ∀ a, J.index (u a) = E.index (v a) ∧
      ∀ i : Fin k, J.field.freeInput (J.anchors.point (u a)) (J.oldFree i) =
        E.field.freeInput (E.anchors.point (v a)) (E.oldFree i)

end Retention

end Hilbert16.CleanRoom
