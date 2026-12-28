import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # The stores recognized by the exponent table

A named monomial has no analytic calls. Every earlier slot it
reads is itself a named monomial. After collection its sole
term has the exponent of the current monomial. A store requiring
a divisor or an analytic comparison is therefore retained when
monomial names are expanded.
Source: `05-elimination.tex:264–281,283–293,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

theorem PacketFormula.pure_sites (f : PacketFormula d n m k)
    (known : ℕ → Option (Space m)) (γ : Space m) (pure : f.pureExponent known = some γ) :
    f.calls = [] ∧ (∀ j, f.readsSlot j → (known j).isSome) ∧
    (f.expose known).products = [(γ, [])] ∧ (f.expose known).innerExponents = [] := by
  induction f generalizing γ with
  | base i =>
    change known i.val = some γ at pure
    refine ⟨rfl, ?_, ?_⟩
    · intro j read
      change i.val = j at read
      subst j
      rw [pure]
      rfl
    · simp [expose, pure, products, innerExponents]
  | monomial ν =>
    obtain rfl : ν = γ := Option.some.inj pure
    exact ⟨rfl, fun _ h => False.elim h, rfl, rfl⟩
  | mul f g ih jh =>
    rw [pureExponent] at pure
    obtain ⟨a, ha, rest⟩ := from_bind pure
    obtain ⟨b, hb, eq⟩ := from_bind rest
    obtain rfl : a + b = γ := Option.some.inj eq
    obtain ⟨fc, fr, fp, fi⟩ := ih a ha
    obtain ⟨gc, gr, gp, gi⟩ := jh b hb
    refine ⟨by simp [calls, fc, gc], fun j read => Or.elim read (fr j) (gr j), ?_⟩
    simp [expose, products, fp, gp, joinTerm, innerExponents, fi, gi]
  | _ => simp [pureExponent] at pure

variable {T : Type} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem Endpoint.compared_store_not_pure (E : Endpoint source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (ok : (E.history.packet f).isSome) (pos : ((E.history.packet f).get ok).Positive)
    (site : f.calls ≠ [] ∨ ∃ γ ∈ (f.exposed E.instructions).exponents,
      exponentOfCoordinates E.m γ < 0) :
    f.pureExponent (Factors.named E.m E.instructions) = none := by
  cases eq : f.pureExponent (Factors.named E.m E.instructions) with
  | none => rfl
  | some γ =>
    obtain ⟨empty, _, outer, inner⟩ := f.pure_sites _ γ eq
    rcases site with call | ⟨ν, seen, neg⟩
    · exact (call empty).elim
    · simp only [PacketFormula.exposed, PacketFormula.exponents, outer, inner, List.map_cons,
        List.map_nil, List.append_nil, List.mem_singleton] at seen
      subst ν
      exact (not_lt_of_ge (E.pure_order f ok pos γ eq) neg).elim

#print axioms PacketFormula.pure_sites
#print axioms Endpoint.compared_store_not_pure

end Hilbert16.CleanRoom
