import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveMonomials
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # Current scales at the actual images of the final hit

Each step computes the same current scales at its input and output.
Hence the two-sided test on monomial generators at a completed hit
gives the test at its image under every earlier input map.
Source: `05-elimination.tex:69–82,295–308,419–423,508–526,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

def Current {N m : ℕ} (ps : List (Position source N)) (x : Space N) (z : Space m) : Prop :=
  ∀ p ∈ ps, ∃ hm : m = p.before.m, ∀ i,
    p.before.field.scale (p.input x) (Fin.cast hm i) = z i

theorem Current.append {N : ℕ} (D : Endpoint source) (i : Instruction)
    (f : Space N → Space (D.n + D.k)) (s : ℕ → ℕ) {x : Space N} {z : Space D.m}
    (prior : Current D.path (f x) (D.field.scale (f x))) (step : D.field.scale (f x) = z) :
    Current (Position.append D D.path i f s) x z := by
  subst z
  intro p hp
  rcases List.mem_append.mp hp with prev | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp prev
    exact prior q hq
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨rfl, fun _ => rfl⟩

end Position

theorem StageChain.current {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (x : Space (n + k)) (hx : x ∈ (Y 0).core.realDomain) :
    Position.Current H.path x ((Y 0).scale x) := by
  induction H with
  | start O _ => intro p hp; simp [path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.Current.append H.endpoint (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose)
      (ih _ ((Stage.store_restriction Y B f ok r can).real_subset hx))
      (Stage.store_scale Y B f ok can hx).symm
  | @move _ _ _ _ _ _ Y B H M ok _ ih =>
    have step := ((M.calculate Y).get ok).property.2 0
    exact Position.Current.append H.endpoint M.instruction (M.input k) id
      (ih _ ((step.2.1 x).mp hx))
      ((step.2.2.1 x hx).2.symm.trans (Stage.scalar_scale (M.slots Y ok 0) x hx).2)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact Position.Current.append H.endpoint (.solve b u idx) J.input s
      (ih _ (J.actual 0 hx).1) (scalar_scale_eq J 0 hx).symm
  | adjust H _ _ _ _ ih =>
    exact Position.Current.append H.endpoint .adjust id id (ih _ hx) rfl
  | @narrow _ _ _ _ Y _ H U W h _ ih =>
    have cut := recutField_restriction U W (Y 0) (h.choose 0) (h.choose_spec.complex 0)
    exact Position.Current.append H.endpoint (.narrow U W) id id (ih _ (cut.domain_subset hx))
      (cut.scale x hx).symm
  | subsequence H s _ ih =>
    exact Position.Current.append H.endpoint .select id s (ih _ hx) rfl

variable {X I E U : Endpoint source}

theorem Endpoint.Earlier.current (h : U.Earlier E) :
    ∃ hm : E.m = U.m, ∀ x ∈ E.field.core.realDomain, ∀ i,
      U.field.scale (U.inputAt E h x) (Fin.cast hm i) = E.field.scale x i := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · exact ⟨rfl, fun _ _ _ => by simp [inputAt]⟩
  · obtain ⟨hm, _⟩ := E.history.chain.current _ (E.anchors.admissible 0) p hp
    refine ⟨hm, fun x hx i => ?_⟩
    rw [inputAt_before hp]
    exact (E.history.chain.current x hx p hp).choose_spec i

theorem Segment.generatorsAt_of_final (C : Segment X I E) (ρ : ℕ → ℝ) (D : PrefixData I)
    (final : C.GeneratorsAt E ρ D) (h : U.Earlier E) : C.GeneratorsAt U ρ D := by
  obtain ⟨hm, eq⟩ := h.current
  obtain ⟨self, same, bounds⟩ := final
  refine ⟨h, same.trans hm, fun γ hγ => ?_⟩
  have b := bounds γ hγ
  rw [Endpoint.inputAt_refl self] at b
  have feq : (fun a i => U.field.scale (U.inputAt E h (E.anchors.point a))
      (Fin.cast (same.trans hm) i)) =
      (fun a i => E.field.scale (E.anchors.point a) (Fin.cast same i)) :=
    funext fun a => funext fun i => eq _ (E.anchors.admissible a) (Fin.cast same i)
  rw [feq]
  exact b

#print axioms StageChain.current
#print axioms Endpoint.Earlier.current
#print axioms Segment.generatorsAt_of_final

end Hilbert16.CleanRoom
