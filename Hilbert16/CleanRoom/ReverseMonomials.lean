import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaBounded
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaMapReverse
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseBlock
import Hilbert16.CleanRoom.ReverseFixed
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.Retest.PrefixSupport
/-! # Reverse Taylor polynomials of monomials after the reverse block

A nonnegative-order monomial is a positive formula, so its reverse Taylor
polynomial in the transverse input can be stored like those of the base
slots. Storing a list of them keeps the types of the start, the identity
input map, the anchors, the earlier slots, the scale, the rooms and the
width; each new slot is, on the room, the reverse Taylor polynomial of its
monomial on the start. Every new change is a store.
Source: `05-elimination.tex:254–300`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Change.cast_store_isStore {m k m' k' d n : ℕ} (hm : m = m') (hk : k = k')
    (f : PacketFormula d n m k) :
    ∃ (d' n' : ℕ) (g : PacketFormula d' n' m' k'), Change.cast hm hk (.store f) = .store g := by
  subst hm
  subst hk
  exact ⟨d, n, f, rfl⟩

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem reverse_monomials_fixed
    (closure : ∀ (E : Endpoint source) (g : PacketFormula (E.d + 1) E.n E.m E.k),
      Stage.wellFormed E.slots E.anchors g → E.history.Formed g)
    {X I : Endpoint source} {n' : ℕ} (hn : I.n = n' + 1) (depth : ℕ)
    {r : ℕ} (γ : Fin r → Space I.m) (order : ∀ t, 0 ≤ exponentOfCoordinates I.m (γ t))
    (w : StageWidth I) {e : ℕ} (he : I.d + 1 ≤ e + 1)
    (Y' : Fin (e + 1) → RealPacketField I.Tag I.F I.n I.b)
    (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
    (W : Segment X I H'.endpoint)
    (validW : ∀ (j : ℕ) (c : Change I.m I.k), W.changes[j]? = some c → W.validChange j c)
    (kW : I.AnchorsKept H'.endpoint W.earlier) (idW : I.inputAt H'.endpoint W.earlier = id)
    (shiftW : ∃ N : ℕ, ∀ a, I.indexAt H'.endpoint W.earlier a = a + N)
    (baseW : ∀ j : Fin (I.d + 1), (Y' (Fin.castLE he j)).value = (I.slots j).value)
    (scaleW : EqOn (Y' 0).scale (I.slots 0).scale (Y' 0).core.realDomain)
    (roomW : ∀ {k' : ℕ} (free : Fin k' → Fin I.k) (ρ : ℕ → ℝ) (pw : ℕ),
      (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
      RoomIn I.anchors.point ρ pw (frozenSlice free I.anchors.point) I.field.core.realDomain →
      RoomIn H'.endpoint.anchors.point (ρ ∘ I.indexAt H'.endpoint W.earlier) pw
        (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain)
    {i : ℕ} (v : StageWidth H'.endpoint) (hv : HEq v (w.shift i)) (regv : v.Regular H'.endpoint)
    (vW : ∀ x ∈ H'.endpoint.field.core.realDomain,
      H'.value v.formula x = I.history.value w.formula x) (hei : e = I.d + i) :
    ∀ (t : ℕ) (ht : t ≤ r),
      ∃ (Y'' : Fin (e + t + 1) → RealPacketField I.Tag I.F I.n I.b)
        (B'' : PacketRegimeWitness (Y'' 0).core) (H'' : StageHistory source Y'' B'')
        (W'' : Segment X I H''.endpoint) (extra : List (Change I.m I.k)),
        W''.retention = W.retention ∧ W''.clock = W.clock ∧
        (∀ (j : ℕ) (c : Change I.m I.k), W''.changes[j]? = some c → W''.validChange j c) ∧
        W''.changes = W.changes ++ extra ∧ extra.length = t ∧
        (∀ c ∈ extra, c.Auxiliary) ∧
        H''.endpoint.instructions.length = H'.endpoint.instructions.length + t ∧
        (∀ (s : ℕ) (hs : s < t),
          H''.endpoint.instructions[H'.endpoint.instructions.length + s]? =
            some (.absorb ((PacketFormula.monomial (γ ⟨s, by omega⟩) :
              PacketFormula (e + 1 + s) I.n I.m I.k).reverseTaylor ⟨n', by omega⟩ depth))) ∧
        I.AnchorsKept H''.endpoint W''.earlier ∧ I.inputAt H''.endpoint W''.earlier = id ∧
        (∃ N : ℕ, ∀ a, I.indexAt H''.endpoint W''.earlier a = a + N) ∧
        (∀ j : Fin (e + 1), (Y'' (Fin.castLE (by omega) j)).value = (Y' j).value) ∧
        (∀ x ∈ (Y'' 0).core.realDomain, x ∈ (Y' 0).core.realDomain) ∧
        EqOn (Y'' 0).scale (I.slots 0).scale (Y'' 0).core.realDomain ∧
        (∀ (s : ℕ) (hs : s < t), ∀ x ∈ (Y'' 0).core.realDomain,
          (Y'' ⟨e + 1 + s, by omega⟩).value x =
            I.history.value ((PacketFormula.monomial (γ ⟨s, by omega⟩) :
              PacketFormula (I.d + 1) I.n I.m I.k).reverseTaylor ⟨n', by omega⟩ depth) x) ∧
        (∀ {k' : ℕ} (free : Fin k' → Fin I.k) (ρ : ℕ → ℝ) (pw : ℕ),
          (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
          RoomIn I.anchors.point ρ pw (frozenSlice free I.anchors.point) I.field.core.realDomain →
          RoomIn H''.endpoint.anchors.point (ρ ∘ I.indexAt H''.endpoint W''.earlier) pw
            (frozenSlice free H''.endpoint.anchors.point) H''.endpoint.field.core.realDomain) ∧
        ∃ v'' : StageWidth H''.endpoint, HEq v'' (w.shift (i + t)) ∧ v''.Regular H''.endpoint ∧
          ∀ x ∈ H''.endpoint.field.core.realDomain,
            H''.value v''.formula x = I.history.value w.formula x := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Y', B', H', W, [], rfl, rfl, validW, by simp, rfl, by simp, rfl, fun s hs => absurd hs (Nat.not_lt_zero s),
      kW, idW, shiftW,
      fun j => rfl, fun _ hx => hx, scaleW, fun s hs => absurd hs (Nat.not_lt_zero s), roomW, v, hv, regv, vW⟩
  | succ t ih =>
    intro ht
    obtain ⟨Y'', B'', H'', W'', extra, hret, hclock, validW'', hch, hlen, hstore, nsteps, formula, kW'', idW'',
      shiftW'', baseW'', domW'', scaleW'', slotsW'', roomW'', v'', hv'', regv'', vW''⟩ := ih (by omega)
    let γt : Space I.m := γ ⟨t, by omega⟩
    let f : PacketFormula (e + t + 1) I.n I.m I.k := .monomial γt
    let w' : Fin I.n := ⟨n', by omega⟩
    obtain ⟨ok, -, -⟩ := closure H''.endpoint f trivial
    have pos : ((H''.packet f).get ok).Positive :=
      (H''.formula_bounded f trivial ok fun γ' hγ' => by
        rw [show γ' = γt from hγ'] at *
        exact monomial_boundedNear (Y'' 0) B'' γt (order _)).2
    obtain ⟨adm', ok', pos', stored', valid'⟩ :=
      H''.reverse_store_valid (closure H''.endpoint) W'' validW'' f trivial ok pos w' depth
    have idS := H''.absorb_inputAt _ adm' ok' pos' stored'
      (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier
    have inside : ∀ x ∈ (Stage.store Y'' B'' (f.reverseTaylor w' depth) ok' stored' 0).core.realDomain,
        x ∈ (Y'' 0).core.realDomain := by
      intro x hx
      have ee := Endpoint.Earlier.inside
        (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier x hx
      rwa [congrFun idS x] at ee
    refine ⟨_, _, H''.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored',
      W''.extend (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored'),
      extra ++ (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').changes.map
        (Change.cast W''.sameFlag.symm W''.sameFree.symm),
      hret, hclock, valid', ?_, ?_, ?_, ?_, ?_,
      kW''.trans (H''.absorb_anchorsKept _ adm' ok' pos' stored'
        (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨v''.exponent, v''.strict, v''.unit.map Fin.castSucc id id id⟩, ?_,
      H''.width_regular_absorb _ adm' ok' pos' stored' v'' regv'', ?_⟩
    · -- the changes
      rw [Segment.extend_changes W'' _, hch, List.append_assoc]
    · -- one more change
      rw [List.length_append, hlen]
      rfl
    · -- every new change is a store
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact hstore c h
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h
        have ee : c₀ = .store (f.reverseTaylor w' depth) := by
          have single : (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').changes =
              [.store (f.reverseTaylor w' depth)] := rfl
          rw [single] at hc₀
          exact List.mem_singleton.mp hc₀
        rw [ee]
        exact (Change.Auxiliary.reverse (d := e + t + 1) (k := I.k) γt
          (order _) w' depth).cast _ _
    · rw [H''.absorb_instructions _ adm' ok' pos' stored', List.length_append, nsteps]
      simp only [List.length_singleton, Nat.add_assoc]
    · intro s hs
      rw [H''.absorb_instructions _ adm' ok' pos' stored']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with lt | eq
      · rw [List.getElem?_append_left (by omega)]
        exact formula s lt
      · subst s
        rw [← nsteps, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        have count : e + t + 1 = e + 1 + t := by omega
        have align (u v : ℕ) (same : u = v) :
            Instruction.absorb ((PacketFormula.monomial γt : PacketFormula u I.n I.m I.k).reverseTaylor w' depth) =
              Instruction.absorb ((PacketFormula.monomial γt : PacketFormula v I.n I.m I.k).reverseTaylor w' depth) := by
          subst v
          rfl
        exact congrArg some (align _ _ count)
    · -- the input map
      funext x
      have t := congrFun (Endpoint.inputAt_trans W''.earlier
        (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier) x
      exact t.trans ((congrArg (I.inputAt H''.endpoint W''.earlier) (congrFun idS x)).trans
        (congrFun idW'' x))
    · -- the index map
      obtain ⟨N, hN⟩ := shiftW''
      have seg := (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier
      have e₁ := Endpoint.indexAt_trans W''.earlier seg
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, H''.endpoint.indexAt
          (H''.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored').endpoint seg =
          fun a => a + N₀ :=
        ⟨_, H''.absorb_indexAt (f.reverseTaylor w' depth) adm' ok' pos' stored' seg⟩
      refine ⟨N₀ + N, fun a => ?_⟩
      have t := congrFun e₁ a
      rw [hN₀] at t
      simp only [Function.comp_apply] at t
      rw [hN] at t
      exact t.trans (by omega)
    · -- the earlier slots
      intro j
      have ee : (Fin.castLE (by omega) j : Fin (e + (t + 1) + 1)) =
          Fin.castSucc (Fin.castLE (by omega) j : Fin (e + t + 1)) := Fin.ext rfl
      show (Stage.store Y'' B'' (f.reverseTaylor w' depth) ok' stored'
        (Fin.castLE (by omega) j)).value = _
      rw [ee]
      exact (Stage.store_value_castSucc Y'' B'' _ ok' stored' _).trans (baseW'' j)
    · -- the domain
      intro x hx
      exact domW'' x (inside x hx)
    · -- the scale
      intro x hx
      exact (Stage.store_scale Y'' B'' _ ok' stored' hx).trans (scaleW'' (inside x hx))
    · -- the stored reverse Taylor slots
      intro s hs x hx
      have hx' := inside x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with lt | eq
      · have ee : (⟨e + 1 + s, by omega⟩ : Fin (e + (t + 1) + 1)) =
            Fin.castSucc (⟨e + 1 + s, by omega⟩ : Fin (e + t + 1)) := Fin.ext rfl
        show (Stage.store Y'' B'' (f.reverseTaylor w' depth) ok' stored'
          ⟨e + 1 + s, by omega⟩).value x = _
        rw [ee]
        exact (congrFun (Stage.store_value_castSucc Y'' B'' _ ok' stored' _) x).trans
          (slotsW'' s lt x hx')
      · subst eq
        have atStep : (H''.absorb _ adm' ok' pos' stored').endpoint.instructions[
            H''.endpoint.instructions.length]? = some (.absorb (f.reverseTaylor w' depth)) := by
          rw [H''.absorb_instructions _ adm' ok' pos' stored']
          simp
        have stored := Endpoint.Earlier.stored
          (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier
          (f.reverseTaylor w' depth) atStep
          ⟨e + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint]; omega)⟩
          (by show e + 1 + s = e + s + 1; omega) x hx
        rw [congrFun idS x] at stored
        refine stored.trans ?_
        have hle : I.d + 1 ≤ e + s + 1 := by omega
        have baseI : ∀ j : Fin (I.d + 1), (Y'' (Fin.castLE hle j)).value = (I.slots j).value := by
          intro j
          have e₀ : (Fin.castLE hle j : Fin (e + s + 1)) =
              Fin.castLE (by omega) (Fin.castLE he j : Fin (e + 1)) := Fin.ext rfl
          rw [e₀, baseW'', baseW]
        have hmap : ((PacketFormula.monomial (γ ⟨s, by omega⟩) :
            PacketFormula (I.d + 1) I.n I.m I.k).reverseTaylor ⟨n', by omega⟩ depth).map
              (Fin.castLE hle) id id id = f.reverseTaylor w' depth := by
          rw [PacketFormula.map_reverseTaylor]
          rfl
        have eqon := PacketFormula.eval_map_eqOn (Fin.castLE hle)
          (base := fun j => (I.slots j).value) (base' := fun j => (Y'' j).value)
          (Y'' 0).core.realDomain_open (fun j => baseI j) scaleW''
          ((PacketFormula.monomial (γ ⟨s, by omega⟩) :
            PacketFormula (I.d + 1) I.n I.m I.k).reverseTaylor ⟨n', by omega⟩ depth)
        show PacketFormula.eval (fun j => (Y'' j).value) (Y'' 0).scale (f.reverseTaylor w' depth) (id x) =
          PacketFormula.eval (fun j => (I.slots j).value) (I.slots 0).scale _ x
        rw [← hmap]
        exact eqon hx'
    · -- the rooms about the anchors
      intro k' free ρ pw unit room
      have seg := (H''.storeSegment (f.reverseTaylor w' depth) adm' ok' pos' stored').earlier
      have R := H''.roomIn_absorb (f.reverseTaylor w' depth) adm' ok' pos' stored'
        (roomW'' free ρ pw unit room)
        ((Endpoint.indexAt_strictMono W''.earlier).tendsto_atTop.eventually unit)
      have e₁ := Endpoint.indexAt_trans W''.earlier seg
      have e₂ := H''.absorb_indexAt (f.reverseTaylor w' depth) adm' ok' pos' stored' seg
      rw [e₂] at e₁
      exact (congrArg (fun g => RoomIn
        (H''.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored').endpoint.anchors.point (ρ ∘ g) pw
        (frozenSlice free
          (H''.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored').endpoint.anchors.point)
        (H''.absorb (f.reverseTaylor w' depth) adm' ok' pos' stored').endpoint.field.core.realDomain)
        e₁).mpr R
    · -- the width
      rw [show i + (t + 1) = (i + t) + 1 by omega, Width.shift_succ]
      exact Width.castSucc_heq
        (by first | rfl | omega | (dsimp only [StageHistory.endpoint]; omega)) rfl
        W''.sameFlag.symm W''.sameFree.symm v'' (w.shift (i + t)) hv''
    · -- the width value
      intro x hx
      have ee := PacketFormula.eval_map_eqOn Fin.castSucc
        (base := fun j => (Y'' j).value)
        (base' := fun j => (Stage.store Y'' B'' (f.reverseTaylor w' depth) ok' stored' j).value)
        (Stage.store Y'' B'' (f.reverseTaylor w' depth) ok' stored' 0).core.realDomain_open
        (fun j => Stage.store_value_castSucc Y'' B'' _ ok' stored' j)
        (Stage.store_scale Y'' B'' _ ok' stored') v''.formula hx
      exact ee.trans (vW'' x (inside x hx))

#print axioms Change.cast_store_isStore
#print axioms reverse_monomials_fixed

end Hilbert16.CleanRoom
