import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RegularWidthCut
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestCollectedExponents
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.CleanRoom.Tools.RetestRememberedMonomials
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.FlagSequences.ExponentTransport
/-! # The named monomials along a closed start

A paired store writes the remembered monomial of the old store, read through
the stage comparison, at the slot of the old name. A quiet store writes a name
which is no slot of an old name. So along a closed pairing the table of the new
chart agrees at the slot of every old name with the table of the old chart, and
a paired store collects the old exponents on the node map.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:233–239,264–289`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A store in the coordinates of its own flags writes its pure exponent at its count. -/
theorem Factors.remember_absorb_same {d n m k : ℕ} (known : ℕ → Option (Space m))
    (f : PacketFormula d n m k) :
    Factors.remember known (.absorb f) = Function.update known d (f.pureExponent known) := by
  simp only [Factors.remember,Fin.cast_refl,Function.comp_id]
  change Function.update known d ((f.map id id id id).pureExponent known) = _
  rw [PacketFormula.map_identity]

private theorem extend_refl {a : ℕ} (c : Space a) :
    extendScaleCoefficient (OrderIso.refl (Fin a)).toOrderEmbedding c = c := by
  funext i
  exact extendScaleCoefficient_old (OrderIso.refl (Fin a)).toOrderEmbedding c i

private theorem map_extend_refl {a : ℕ} (o : Option (Space a)) :
    o.map (extendScaleCoefficient (OrderIso.refl (Fin a)).toOrderEmbedding) = o := by
  cases o with
  | none => rfl
  | some c => exact congrArg some (extend_refl c)

namespace Retention

/-- A paired operation either writes, at the slot of the old count, the old
remembered monomial on the node map, or writes nothing on either side. -/
theorem step.remember_slots {U V : Endpoint source} {g : Retention U V} {i j : Instruction}
    (h : g.step i j) {old : ℕ → Option (Space U.m)} {new : ℕ → Option (Space V.m)}
    (aligned : ∀ l : Fin (U.d+1), new (g.slot l).val = (old l.val).map (extendScaleCoefficient g.node)) :
    (∃ f : PacketFormula (U.d+1) U.n U.m U.k, i = .absorb f ∧
      Factors.remember old i = Function.update old (U.d+1) (f.pureExponent old) ∧
      Factors.remember new j = Function.update new (V.d+1)
        ((f.pureExponent old).map (extendScaleCoefficient g.node))) ∨
    (Factors.remember old i = old ∧ Factors.remember new j = new) := by
  rcases h with ⟨f,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine .inl ⟨f, rfl, Factors.remember_absorb_same old f, ?_⟩
    unfold Retention.raise
    rw [Factors.remember_absorb_same,
      PacketFormula.pureExponent_retest g.slot g.ordinary g.free g.node f aligned]
  all_goals exact .inr ⟨rfl, rfl⟩

/-- A paired operation keeps the agreement of the two tables at the slots of
the old names. -/
theorem StepBody.remember_tables {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}
    {x : Position source (E.n+E.k)} {y : Position source (D.n+D.k)} {g : Retention x.before y.before}
    {t : ℕ → ℕ} (st : p.StepBody s x y g t) {a b : ℕ} (e : Fin a ↪o Fin b) (same : HEq p.node e)
    (ha : x.before.m = a) (hb : y.before.m = b)
    {old : ℕ → Option (Space a)} {new : ℕ → Option (Space b)}
    (inv : ∀ j : Fin (E.d+1), new (p.slot j).val = (old j.val).map (extendScaleCoefficient e)) :
    ∀ j : Fin (E.d+1), Factors.remember new y.instruction (p.slot j).val =
      (Factors.remember old x.instruction j.val).map (extendScaleCoefficient e) := by
  subst ha hb
  have ge : g.node = e := eq_of_heq (st.2.1.1.trans same)
  subst ge
  have aligned : ∀ l : Fin (x.before.d+1),
      new (g.slot l).val = (old l.val).map (extendScaleCoefficient g.node) := by
    intro l
    obtain ⟨j, hj, hs⟩ := st.2.2.2.1 l
    rw [← hs, inv j, hj]
  have absorbed := st.2.2.2.2.1
  rcases st.2.2.1.remember_slots aligned with ⟨f, hi, ho, hn⟩ | ⟨ho, hn⟩
  · rw [hi] at absorbed
    obtain ⟨j₀, hj₀, hs₀⟩ := absorbed
    intro j
    rw [ho, hn]
    by_cases hj : j = j₀
    · subst hj
      rw [hs₀, hj₀, Function.update_self, Function.update_self]
    · have ne₁ : (p.slot j).val ≠ y.before.d+1 := by
        rw [← hs₀]
        intro h
        exact hj (p.slot.injective (Fin.ext h))
      have ne₂ : j.val ≠ x.before.d+1 := by
        rw [← hj₀]
        intro h
        exact hj (Fin.ext h)
      rw [Function.update_of_ne ne₁, Function.update_of_ne ne₂]
      exact inv j
  · intro j
    rw [ho, hn]
    exact inv j

/-- A quiet operation writes no slot of an old name. -/
theorem quietWithNames.remember_tables {E D : Endpoint source} {p : Retention E D} {i : Instruction}
    (q : p.quietWithNames i) {b : ℕ} (new : ℕ → Option (Space b)) (j : Fin (E.d+1)) :
    Factors.remember new i (p.slot j).val = new (p.slot j).val := by
  cases i
  case absorb d n' m' k' f =>
    have fresh : (p.slot j).val ≠ d := fun h => q.2 ⟨j, h⟩
    simp only [Factors.remember]
    split
    · exact Function.update_of_ne fresh _ _
    · rfl
  all_goals rfl

private theorem tables_fold {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}
    {xs : List (Position source (E.n+E.k))} {ys : List (Position source (D.n+D.k))}
    (h : PairedPaths (p.EmbeddedFreeStep s)
      (fun y => p.quietWithNames y.instruction ∨ y.instruction = .adjust) xs ys)
    {a b : ℕ} (e : Fin a ↪o Fin b) (same : HEq p.node e) :
    (∀ x ∈ xs, x.before.m = a) → (∀ y ∈ ys, y.before.m = b) →
    ∀ (old : ℕ → Option (Space a)) (new : ℕ → Option (Space b)),
      (∀ j : Fin (E.d+1), new (p.slot j).val = (old j.val).map (extendScaleCoefficient e)) →
      ∀ j : Fin (E.d+1), (ys.map Position.instruction).foldl Factors.remember new (p.slot j).val =
        ((xs.map Position.instruction).foldl Factors.remember old j.val).map (extendScaleCoefficient e) := by
  induction h with
  | nil => intro _ _ old new inv; exact inv
  | @pair x y xs ys r _ ih =>
    intro ha hb old new inv
    obtain ⟨g, t, st⟩ := r
    have st' : p.StepBody s x y g t := st
    simp only [List.map_cons, List.foldl_cons]
    exact ih (fun x' hx' => ha x' (List.mem_cons_of_mem _ hx'))
      (fun y' hy' => hb y' (List.mem_cons_of_mem _ hy')) _ _
      (st'.remember_tables e same (ha x List.mem_cons_self) (hb y List.mem_cons_self) inv)
  | @quiet y xs ys q _ ih =>
    intro ha hb old new inv
    simp only [List.map_cons, List.foldl_cons]
    refine ih ha (fun y' hy' => hb y' (List.mem_cons_of_mem _ hy')) _ _ ?_
    rcases q with q | q
    · exact fun j => (quietWithNames.remember_tables q new j).trans (inv j)
    · intro j
      rw [q]
      exact inv j

/-- A closed start keeps the named monomials at the slots of the old names.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:264–281`. -/
theorem Closed.tables {flag : StoreFlag} {U V : Endpoint source} {g : Retention U V} {t : ℕ → ℕ} {strict : Bool}
    (h : g.Closed t strict) :
    ∀ j : Fin (U.d+1), Factors.named V.m V.instructions (g.slot j).val =
      (Factors.named U.m U.instructions j.val).map (extendScaleCoefficient g.node) := by
  cases h with
  | unchanged _ =>
    intro j
    exact (map_extend_refl _).symm
  | stage here pairs =>
    exact tables_fold pairs.forget g.node HEq.rfl
      (fun x hx => by have := (U.before_earlier hx).current.choose; omega)
      (fun y hy => by have := (V.before_earlier hy).current.choose; omega) _ _ (fun _ => rfl)

/-- A paired store collects the old exponents on the node map, when the two
tables agree at the slots of the old names. -/
theorem step.collected_slots {U V : Endpoint source} {g : Retention U V} {i j : Instruction}
    (h : g.step i j) (old new : List Instruction)
    (aligned : ∀ l : Fin (U.d+1), Factors.named V.m new (g.slot l).val =
      (Factors.named U.m old l.val).map (extendScaleCoefficient g.node)) :
    Factors.collectedStore V.m new j =
      (Factors.collectedStore U.m old i).map (extendScaleCoefficient g.node) := by
  rcases h with ⟨f,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [Factors.collectedStore,dite_eq_left rfl,Fin.cast_refl,Function.comp_id,
      PacketFormula.exposed,Retention.raise]
    rw [PacketFormula.expose_retest g.slot g.ordinary g.free g.node f aligned,
      PacketFormula.exponents_retest]
    simp
  all_goals rfl

/-- The operations of a pair through a closed stage comparison collect the same
exponents on the node map, each read after its own chart.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:264–289`. -/
theorem StepPair.collected {E K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    {x : Position source (E.n+E.k)} {y : Position source (K.n+K.k)} (h : p.StepPair s x y) :
    ∃ g : Retention x.before y.before, p.sameInsertion g ∧ g.step x.instruction y.instruction ∧
      Factors.collectedStore y.before.m y.before.instructions y.instruction =
        (Factors.collectedStore x.before.m x.before.instructions x.instruction).map
          (extendScaleCoefficient g.node) := by
  obtain ⟨g, t, cl, _, st, _⟩ := h
  exact ⟨g, st.2.1, st.2.2.1, st.2.2.1.collected_slots _ _ cl.tables⟩

/-- The quiet stores of a start pay no charge: every quiet operation of the new
path, read after the part of the path before it, has an empty charge. -/
def QuietStoresFree {E D : Endpoint source} (p : Retention E D) : Prop :=
  ∀ (i : ℕ) (y : Position source (D.n+D.k)), D.path[i]? = some y → p.quietWithNames y.instruction →
    Factors.charge D.F (D.instructions.take i) y.instruction = []

/-- An operation which writes a name is quiet exactly when that name is no slot
of an old name. -/
theorem quietWithNames_iff_of_write {E D : Endpoint source} (p : Retention E D) {i : Instruction}
    {c : ℕ} (w : i.writesSlot = some c) :
    p.quietWithNames i ↔ c ∉ range (fun j => (p.slot j).val) := by
  cases i
  case absorb c' n' m' k' f =>
    have hc : c' = c := Option.some.inj w
    subst hc
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  all_goals simp [Instruction.writesSlot] at w

/-- Quiet operations which write no name have no charge. -/
theorem NoQuietStores.quietStoresFree {E D : Endpoint source} {p : Retention E D}
    (h : p.NoQuietStores) : p.QuietStoresFree := by
  intro i y hy q
  have none := h y (List.mem_of_getElem? hy) q
  revert none
  cases y.instruction
  all_goals intro none
  all_goals first | rfl | simp [Instruction.writesSlot] at none

/-- The unchanged start has no quiet store. -/
theorem identity_noQuietStores (X : Endpoint source) : (Retention.identity X).NoQuietStores :=
  noQuietStores_of_count _ rfl

/-- A start without quiet stores followed by a closed start without quiet stores
has none: a name of the last chart outside the composite slots is outside the
slots of the second start, or is written by the partner of an old store
outside the slots of the first. -/
theorem NoQuietStores.compose {X I J : Endpoint source} {r : Retention X I} {q : Retention I J}
    {t : ℕ → ℕ} (hr : r.NoQuietStores) (hq : q.NoQuietStores) (cl : q.Closed t) :
    (r.compose q).NoQuietStores := by
  intro y hy quiet
  cases hw : y.instruction.writesSlot with
  | none => rfl
  | some N =>
    exfalso
    have outside := ((r.compose q).quietWithNames_iff_of_write hw).mp quiet
    by_cases inQ : N ∈ range (fun j => (q.slot j).val)
    · cases cl with
      | unchanged _ =>
        by_cases inR : N ∈ range (fun j => (r.slot j).val)
        · obtain ⟨l, hl⟩ := inR
          exact outside ⟨l, hl⟩
        · have none := hr y hy ((r.quietWithNames_iff_of_write hw).mpr inR)
          rw [hw] at none
          cases none
      | stage here pairs =>
        rcases pairs.forget.target_mem y hy with qy | ⟨x, hx, step⟩
        · rcases qy with qy | adj
          · have none := hq y hy qy
            rw [hw] at none
            cases none
          · rw [adj] at hw
            cases hw
        · obtain ⟨g, t', st⟩ := step
          have st' : q.StepBody t x y g t' := st
          have absorbed := st'.2.2.2.2.1
          rcases st'.2.2.1 with ⟨f, hx', hy'⟩ | ⟨_,_,_,_,_,hy',_⟩ | ⟨_,_,_,hy'⟩ |
              ⟨_,_,_,_,_,hy',_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,hy',_⟩ |
              ⟨_,_,_,_,_,hy',_,_⟩ | ⟨_,hy'⟩ | ⟨_,hy'⟩
          · rw [hx'] at absorbed
            obtain ⟨j₀, hj₀, hs₀⟩ := absorbed
            rw [hy'] at hw
            have hN : y.before.d + 1 = N := Option.some.inj hw
            have hsN : (q.slot j₀).val = N := hs₀.trans hN
            have hwx : x.instruction.writesSlot = some j₀.val := by
              rw [hx', hj₀]
              rfl
            by_cases inR : j₀.val ∈ range (fun j => (r.slot j).val)
            · obtain ⟨l, hl⟩ := inR
              have hl' : r.slot l = j₀ := Fin.ext hl
              apply outside
              refine ⟨l, ?_⟩
              show (q.slot (r.slot l)).val = N
              rw [hl']
              exact hsN
            · have none := hr x hx ((r.quietWithNames_iff_of_write hwx).mpr inR)
              rw [hwx] at none
              cases none
          all_goals (rw [hy'] at hw; simp [Instruction.writesSlot] at hw)
    · have none := hq y hy ((q.quietWithNames_iff_of_write hw).mpr inQ)
      rw [hw] at none
      cases none

end Retention

#print axioms Factors.remember_absorb_same
#print axioms Retention.step.remember_slots
#print axioms Retention.StepBody.remember_tables
#print axioms Retention.quietWithNames.remember_tables
#print axioms Retention.Closed.tables
#print axioms Retention.step.collected_slots
#print axioms Retention.StepPair.collected
#print axioms Retention.quietWithNames_iff_of_write
#print axioms Retention.NoQuietStores.quietStoresFree
#print axioms Retention.NoQuietStores.compose

end Hilbert16.CleanRoom
