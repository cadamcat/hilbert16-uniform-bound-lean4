import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
/-!
# Evaluations, atoms and formulas of a restricted core

The restricted core has literally the same raw atlas, backgrounds, logarithms,
background atlases and cutoffs as the old core, so evaluations, atoms and
formulas are copied in both directions without change.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

namespace ProductRoom

variable (D : ProductRoom C) {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- An evaluation of the old core is an evaluation of the restricted core. -/
def toEval (E : PacketEvaluation C T) : PacketEvaluation D.core T where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-- An evaluation of the restricted core is an evaluation of the old core. -/
def ofEval (E : PacketEvaluation D.core T) : PacketEvaluation C T where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-- Retained determinations of the restricted core are those of the old core. -/
def ofFlagEval (E : PacketFlagEvaluation D.core T) : PacketFlagEvaluation C T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-- Atoms of the restricted core are atoms of the old core. -/
def ofAtom : PacketAtom D.core → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

/-- Atoms of the old core are atoms of the restricted core. -/
def toAtom : PacketAtom C → PacketAtom D.core
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

@[simp] theorem ofAtom_toAtom (a : PacketAtom C) : D.ofAtom (D.toAtom a) = a := by
  cases a <;> rfl

@[simp] theorem toAtom_ofAtom (a : PacketAtom D.core) : D.toAtom (D.ofAtom a) = a := by
  cases a <;> rfl

theorem ofAtom_function (a : PacketAtom D.core) : (D.ofAtom a).function = a.function := by
  cases a <;> rfl

theorem toAtom_function (a : PacketAtom C) : (D.toAtom a).function = a.function := by
  cases a <;> rfl

theorem toAtom_domain (E : PacketEvaluation C T) (a : PacketAtom C) :
    (D.toAtom a).domain (D.toEval E) = a.domain E := by
  cases a <;> rfl

theorem ofAtom_domain (E : PacketEvaluation D.core T) (a : PacketAtom D.core) :
    (D.ofAtom a).domain (D.ofEval E) = a.domain E := by
  cases a <;> rfl

theorem toAtom_lift (E : PacketEvaluation C T) (a : PacketAtom C) :
    ((D.toAtom a).evaluation (D.toEval E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

theorem ofAtom_lift (E : PacketEvaluation D.core T) (a : PacketAtom D.core) :
    ((D.ofAtom a).evaluation (D.ofEval E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

theorem toAtom_jet (E : PacketEvaluation C T) (a : PacketAtom C) :
    ((D.toAtom a).evaluation (D.toEval E)).jet = (a.evaluation E).jet := by
  cases a <;> rfl

theorem ofAtom_jet (E : PacketEvaluation D.core T) (a : PacketAtom D.core) :
    ((D.ofAtom a).evaluation (D.ofEval E)).jet = (a.evaluation E).jet := by
  cases a <;> rfl

/-- Formulas of the old core are formulas of the restricted core. -/
def toFormula : PacketFormula C → PacketFormula D.core
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (D.toAtom a)
  | .add f g => .add (toFormula f) (toFormula g)
  | .mul f g => .mul (toFormula f) (toFormula g)
  | .inv f => .inv (toFormula f)
  | .exp f => .exp (toFormula f)
  | .differentiate slot f => .differentiate slot (toFormula f)

/-- Formulas of the restricted core are formulas of the old core. -/
def ofFormula : PacketFormula D.core → PacketFormula C
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (D.ofAtom a)
  | .add f g => .add (ofFormula f) (ofFormula g)
  | .mul f g => .mul (ofFormula f) (ofFormula g)
  | .inv f => .inv (ofFormula f)
  | .exp f => .exp (ofFormula f)
  | .differentiate slot f => .differentiate slot (ofFormula f)

theorem toFormula_atoms (f : PacketFormula C) :
    (D.toFormula f).atoms = f.atoms.map D.toAtom := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g hf hg => simp [toFormula, PacketFormula.atoms, hf, hg]
  | mul f g hf hg => simp [toFormula, PacketFormula.atoms, hf, hg]
  | inv f hf => simpa [toFormula, PacketFormula.atoms] using hf
  | exp f hf => simpa [toFormula, PacketFormula.atoms] using hf
  | differentiate s f hf => simpa [toFormula, PacketFormula.atoms] using hf

theorem ofFormula_atoms (f : PacketFormula D.core) :
    (D.ofFormula f).atoms = f.atoms.map D.ofAtom := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g hf hg => simp [ofFormula, PacketFormula.atoms, hf, hg]
  | mul f g hf hg => simp [ofFormula, PacketFormula.atoms, hf, hg]
  | inv f hf => simpa [ofFormula, PacketFormula.atoms] using hf
  | exp f hf => simpa [ofFormula, PacketFormula.atoms] using hf
  | differentiate s f hf => simpa [ofFormula, PacketFormula.atoms] using hf

theorem toFormula_eval (v : PacketAtom D.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) :
    (D.toFormula f).eval v = f.eval (fun a => v (D.toAtom a)) := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g hf hg => simp only [toFormula, PacketFormula.eval, hf, hg]
  | mul f g hf hg => simp only [toFormula, PacketFormula.eval, hf, hg]
  | inv f hf => simp only [toFormula, PacketFormula.eval, hf]
  | exp f hf => simp only [toFormula, PacketFormula.eval, hf]
  | differentiate s f hf => simp only [toFormula, PacketFormula.eval, hf]

theorem ofFormula_eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula D.core) :
    (D.ofFormula f).eval v = f.eval (fun a => v (D.ofAtom a)) := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g hf hg => simp only [ofFormula, PacketFormula.eval, hf, hg]
  | mul f g hf hg => simp only [ofFormula, PacketFormula.eval, hf, hg]
  | inv f hf => simp only [ofFormula, PacketFormula.eval, hf]
  | exp f hf => simp only [ofFormula, PacketFormula.eval, hf]
  | differentiate s f hf => simp only [ofFormula, PacketFormula.eval, hf]

theorem toFormula_regular (v : PacketAtom D.core → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (x : ComplexSpace (n + k)) :
    (D.toFormula f).RegularAt v x ↔ f.RegularAt (fun a => v (D.toAtom a)) x := by
  induction f generalizing x with
  | constant => rfl
  | coordinate => rfl
  | atom a => rfl
  | add f g hf hg => simp only [toFormula, PacketFormula.RegularAt, hf, hg]
  | mul f g hf hg => simp only [toFormula, PacketFormula.RegularAt, hf, hg]
  | inv f hf => simp only [toFormula, PacketFormula.RegularAt, hf, toFormula_eval]
  | exp f hf => simp only [toFormula, PacketFormula.RegularAt, hf]
  | differentiate s f hf => simp only [toFormula, PacketFormula.RegularAt, hf]

/-- A formula evaluation of the old core is one of the restricted core. -/
def toFormulaEvaluation {E : PacketEvaluation C T} {f : PacketFormula C} {U : Set ℂ}
    (V : FormulaEvaluation E f U) : FormulaEvaluation (D.toEval E) (D.toFormula f) U where
  atom_domains := by
    intro a ha
    rw [D.toFormula_atoms] at ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    rw [D.toAtom_domain]
    exact V.atom_domains a' ha'
  jet := V.jet
  local_formula := by
    intro z hz
    obtain ⟨W, v, hW, hzW, hatoms, hreg, hjet⟩ := V.local_formula z hz
    refine ⟨W, fun a => v (D.ofAtom a), hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      rw [D.toFormula_atoms] at ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, htag, hdom, heq⟩ := hatoms a' ha'
      refine ⟨(D.toAtom_function a') ▸ r, ?_, ?_, ?_⟩
      · cases a' <;> exact htag
      · cases a' <;> exact hdom
      · cases a' <;> exact heq
    · intro x hx
      rw [D.toFormula_regular]
      simpa using hreg x hx
    · intro word
      rw [D.toFormula_eval]
      simpa using hjet word

end ProductRoom

end Hilbert16.OrdinaryPacketPackages
