import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.PointTaylorRoom
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual background transitions realized in adjacent ambient rooms -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Classical Set Filter
open scoped Topology

private theorem formula_sum_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms :=
  Hilbert16.PacketCalculus.formula_sum_atoms fs a

private theorem formula_sum_eval {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum :=
  Hilbert16.PacketCalculus.formula_sum_eval fs v x

private theorem packetLabel_child_castSucc {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : j.val + 1 < m) :
    PacketLabel.child j α a =
      (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, Fin.snoc α a⟩ : PacketLabel m) := by
  apply Sigma.ext
  · apply Fin.ext
    simp [PacketLabel.child, Fin.castSucc]
  · simp [PacketLabel.child, Fin.val_mk]

private theorem cast_tag {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.tag (cast (congrArg LiftedFunction.Representative h) r) = g.tag r := by
  subst h
  rfl

private theorem cast_value {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) (x : ComplexSpace d) :
    g'.value (cast (congrArg LiftedFunction.Representative h) r) x = g.value r x := by
  subst h
  rfl

private theorem cast_domain {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.domain (cast (congrArg LiftedFunction.Representative h) r) = g.domain r := by
  subst h
  rfl

private theorem factorTerm_value {m d : ℕ} (v : TermValuation m d) (l : Fin m) (α : Space d) :
    (TaylorTerm.factor l α).value v = v.factor (l, α) := by
  simp only [TaylorTerm.value, TaylorTerm.factor, Pi.zero_apply]
  simp only [Nat.cast_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
    Complex.exp_zero, neg_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, one_mul]

private theorem atlasChild_factor_mem {m d : ℕ} (l : Fin m) (α : Space d)
    {children : Finset ℝ} {a : ℝ} (ha : a ∈ children.toList) :
    (l, Fin.snoc α a) ∈ termFactors (atlasChildTerms l α children) := by
  exact mem_termFactors (τ := TaylorTerm.factor l (Fin.snoc α a))
    (by
      unfold atlasChildTerms atlasChildSeries
      rw [List.map_map]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩)
    (by simp [TaylorTerm.factor])

private theorem atlasChild_factor_of_mem {m d : ℕ} (l : Fin m) (α : Space d)
    {children : Finset ℝ} {f : Fin m × Space (d + 1)}
    (hf : f ∈ termFactors (atlasChildTerms l α children)) :
    ∃ a ∈ children.toList, f = (l, Fin.snoc α a) := by
  rw [termFactors, List.mem_toFinset, List.mem_flatMap] at hf
  obtain ⟨τ, hτ, hfτ⟩ := hf
  rw [atlasChildTerms, List.mem_map] at hτ
  obtain ⟨seriesTerm, hseries, rfl⟩ := hτ
  rw [atlasChildSeries, List.mem_map] at hseries
  obtain ⟨a, ha, rfl⟩ := hseries
  rw [TaylorTerm.factor] at hfτ
  exact ⟨a, ha, List.mem_singleton.mp hfτ⟩

private theorem atlasChildSeries_value_eq {m d : ℕ} (v : TermValuation m (d + 1)) (Z : ℂ)
    (l : Fin m) (α : Space d) (children : Finset ℝ) :
    TaylorSeries.value v Z (atlasChildSeries l α children) =
      (children.toList.map fun a =>
        TaylorSeries.weight Z a * v.factor (l, Fin.snoc α a)).sum := by
  unfold TaylorSeries.value atlasChildSeries
  simp only [List.map_map, Function.comp_def]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro a _
  rw [factorTerm_value]

private theorem backgroundTransition_eval_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).eval v x =
      v (PacketAtom.background sign j l) x +
        (-1 : ℂ) * (terms.map fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a)) x).sum := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  refine congrArg (fun t => v (PacketAtom.background sign j l) x + (-1 : ℂ) * t) ?_
  rw [formula_sum_eval]
  simp only [List.map_map, Function.comp_def]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro a _
  simp [PacketFormula.eval]

private theorem backgroundTransition_term_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (a : ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.mul
        (PacketFormula.exp (PacketFormula.mul (PacketFormula.constant (-(a : ℂ)))
          (PacketFormula.exp (PacketFormula.atom (PacketAtom.logarithm sign j j)))))
        (PacketFormula.atom
          (PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a)))).atoms ↔
      c = PacketAtom.logarithm sign j j ∨
        c = PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a) := by
  simp [PacketFormula.atoms]

private theorem mem_backgroundTransition_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) (c : PacketAtom C) :
    c ∈ (PacketFormula.backgroundTransition l sign j terms).atoms ↔
      c = PacketAtom.background sign j l ∨
        ∃ t ∈ terms, c = PacketAtom.logarithm sign j j ∨
          c = PacketAtom.backgroundRaw l sign
            (PacketLabel.child j (0 : Space j.val) t) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff,
    false_or, formula_sum_atoms, List.mem_map]
  constructor
  · rintro (hc | ⟨_f, ⟨t, ht, rfl⟩, hcf⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨t, ht, (backgroundTransition_term_atoms l sign j t c).1 hcf⟩
  · rintro (hc | ⟨t, ht, hc⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨_, ⟨t, ht, rfl⟩, (backgroundTransition_term_atoms l sign j t c).2 hc⟩

/-- One child of the zero-prefix transition lies in the actual background-raw
domain of that child label. -/
private theorem child_domain_on {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (children : List ℝ) {D : Set ℂ}
    (V : FormulaEvaluation E (PacketFormula.backgroundTransition l sign j children) D)
    {a : ℝ} (ha : a ∈ children) :
    D ⊆ E.backgroundRawDomain l sign (PacketLabel.child j 0 a) := by
  refine V.atom_domains (.backgroundRaw l sign (PacketLabel.child j 0 a)) ?_
  exact (mem_backgroundTransition_atoms l sign j children _).2
    (Or.inr ⟨a, ha, Or.inr rfl⟩)

/-- Pointwise factor domains give one Taylor room at the given input. -/
private theorem pointTaylor_at {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val)) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain)
    (hfac : ∀ f ∈ termFactors terms,
      z ∈ E.backgroundRawDomain f.1 sign ⟨band.castSucc, f.2⟩) :
    ∃ S : TaylorRoom C sign band terms,
      T.input z ∈ S.domain ∧ S.room.lift = E.lift sign band := by
  classical
  obtain ⟨room, hx, hroom_lift, -, -⟩ := exists_band_room E sign band hz
  have hfacRep : ∀ f : termFactors terms, ∃ s :
      ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).Representative,
      ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).tag s = E.lift sign band ∧
        T.input z ∈ ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).domain s := by
    intro f
    have hzD := hfac f.1 f.2
    obtain ⟨W', s, _, hzW', hstag, hsloc⟩ :=
      (E.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩).locally_represented z hzD
    exact ⟨s, hstag.trans (E.backgroundRaw_lift f.1.1 sign band f.1.2),
      (hsloc z ⟨hzW', hzD⟩).1⟩
  choose s hs_tag hs_mem using hfacRep
  let Rt : TaylorRoom C sign band terms :=
    { room := room
      factor := s
      factor_lift := fun f => (hs_tag f).trans hroom_lift.symm }
  exact ⟨Rt, (Rt.mem_domain _).mpr ⟨hx, hs_mem⟩, hroom_lift⟩

/-- The transition formula and the adjacent rooms have the same independent jets. -/
private theorem transition_jet_at {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (l : Fin m) (sign : Bool) (j : Fin m)
    (children : Finset ℝ) {D : Set ℂ}
    (V : FormulaEvaluation E
      (PacketFormula.backgroundTransition l sign j children.toList) D)
    (hnext : j.val + 1 < m) {z : ℂ} (hz : z ∈ D)
    (s : CurrentRoom C sign j)
    (hs : s.lift = E.lift sign j) (hxs : T.input z ∈ s.domain)
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
      (atlasChildTerms l (0 : Space j.val) children))
    (hS : S.room.lift = E.lift sign ⟨j.val + 1, hnext⟩)
    (hxS : T.input z ∈ S.domain) :
    ∀ word : List (ComplexDerivativeSlot (n + k)),
      V.jet word z = complexIndependentJet word
        (fun x => (C.background sign j l).value (s.background l) x -
          TaylorSeries.value (S.valuation x) (s.scaleValue j x)
            (atlasChildSeries l (0 : Space j.val) children)) (T.input z) := by
  intro word
  obtain ⟨W, v, hW, hWz, hreps, -, hjet⟩ := V.local_formula z hz
  rw [hjet word]
  let U : Set (ComplexSpace (n + k)) := W ∩ s.domain ∩ S.domain
  have hU : IsOpen U := (hW.inter s.domain_open).inter S.domain_open
  have hxU : T.input z ∈ U := ⟨⟨hWz, hxs⟩, hxS⟩
  have hparent_atom :
      PacketAtom.background (C := C) sign j l ∈
        (PacketFormula.backgroundTransition (C := C) l sign j children.toList).atoms :=
    (mem_backgroundTransition_atoms (C := C) l sign j children.toList
      (PacketAtom.background (C := C) sign j l)).mpr (Or.inl rfl)
  have hagree : EqOn
      ((PacketFormula.backgroundTransition (C := C) l sign j children.toList).eval v)
      (fun x => (C.background sign j l).value (s.background l) x -
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l (0 : Space j.val) children)) U := by
    intro x hx
    have hxW : x ∈ W := hx.1.1
    have hxsx : x ∈ s.domain := hx.1.2
    have hxSx : x ∈ S.domain := hx.2
    have hparent : v (PacketAtom.background sign j l) x =
        (C.background sign j l).value (s.background l) x := by
      obtain ⟨r, htag, hsub, heq⟩ := hreps _ hparent_atom
      have htag1 : (C.background sign j l).tag r = (E.background sign j l).lift := by
        simpa [PacketAtom.function, PacketAtom.evaluation] using htag
      have htags : (C.background sign j l).tag r =
          (C.background sign j l).tag (s.background l) :=
        (htag1.trans (E.background_lift sign j l)).trans
          ((s.background_lift l).trans hs).symm
      exact (heq hxW).trans ((C.background sign j l).overlap r (s.background l) htags
        ⟨hsub hxW, ((s.mem_domain x).mp hxsx).2 l⟩)
    have hchild : ∀ a ∈ children.toList,
        v (PacketAtom.logarithm sign j j) x =
          (C.logarithm sign j j).value (s.logarithm j) x ∧
        v (PacketAtom.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a)) x =
          (S.valuation x).factor (l, Fin.snoc (0 : Space j.val) a) := by
      intro a ha
      have hlog_mem :
          PacketAtom.logarithm (C := C) sign j j ∈
            (PacketFormula.backgroundTransition (C := C) l sign j children.toList).atoms :=
        (mem_backgroundTransition_atoms (C := C) l sign j children.toList
          (PacketAtom.logarithm (C := C) sign j j)).mpr
          (Or.inr ⟨a, ha, Or.inl rfl⟩)
      have hraw_mem :
          PacketAtom.backgroundRaw (C := C) l sign
              (PacketLabel.child j (0 : Space j.val) a) ∈
            (PacketFormula.backgroundTransition (C := C) l sign j children.toList).atoms :=
        (mem_backgroundTransition_atoms (C := C) l sign j children.toList
          (PacketAtom.backgroundRaw (C := C) l sign
            (PacketLabel.child j (0 : Space j.val) a))).mpr
          (Or.inr ⟨a, ha, Or.inr rfl⟩)
      obtain ⟨rL, htagL, hsubL, heqL⟩ := hreps _ hlog_mem
      have htagL1 : (C.logarithm sign j j).tag rL = (E.logarithm sign j j).lift := by
        simpa [PacketAtom.function, PacketAtom.evaluation] using htagL
      have htagsL : (C.logarithm sign j j).tag rL =
          (C.logarithm sign j j).tag (s.logarithm j) :=
        (htagL1.trans (E.logarithm_lift sign j j)).trans
          ((s.logarithm_lift j).trans hs).symm
      have hlog : v (PacketAtom.logarithm sign j j) x =
          (C.logarithm sign j j).value (s.logarithm j) x :=
        (heqL hxW).trans ((C.logarithm sign j j).overlap rL (s.logarithm j) htagsL
          ⟨hsubL hxW, ((s.mem_domain x).mp hxsx).1 j⟩)
      obtain ⟨r, htag, hsub, heq⟩ := hreps _ hraw_mem
      let β : Space (j.val + 1) := Fin.snoc (0 : Space j.val) a
      let g' := (C.backgroundAtlas l).raw sign
        ⟨(⟨j.val + 1, hnext⟩ : Fin m).castSucc, β⟩
      have hg : (PacketAtom.backgroundRaw (C := C) l sign
          (PacketLabel.child j (0 : Space j.val) a)).function = g' :=
        (by rfl : (PacketAtom.backgroundRaw (C := C) l sign
            (PacketLabel.child j (0 : Space j.val) a)).function =
          (C.backgroundAtlas l).raw sign (PacketLabel.child j (0 : Space j.val) a)).trans
          (congrArg ((C.backgroundAtlas l).raw sign)
            (packetLabel_child_castSucc j (0 : Space j.val) a hnext))
      let r' : g'.Representative :=
        cast (congrArg LiftedFunction.Representative hg) r
      have hliftRaw : (E.backgroundRaw l sign
          (PacketLabel.child j (0 : Space j.val) a)).lift =
          E.lift sign ⟨j.val + 1, hnext⟩ := by
        rw [packetLabel_child_castSucc j (0 : Space j.val) a hnext]
        exact E.backgroundRaw_lift l sign ⟨j.val + 1, hnext⟩ β
      have htag1 : (PacketAtom.backgroundRaw l sign
          (PacketLabel.child j (0 : Space j.val) a)).function.tag r =
          (E.backgroundRaw l sign (PacketLabel.child j (0 : Space j.val) a)).lift := by
        simpa [PacketAtom.evaluation] using htag
      have htag' : g'.tag r' = E.lift sign ⟨j.val + 1, hnext⟩ :=
        (cast_tag hg r).trans (htag1.trans hliftRaw)
      let hmem := atlasChild_factor_mem l (0 : Space j.val) ha
      have htagS : g'.tag (S.factor ⟨(l, β), hmem⟩) =
          E.lift sign ⟨j.val + 1, hnext⟩ :=
        (S.factor_lift ⟨(l, β), hmem⟩).trans hS
      have hx_r : x ∈ g'.domain r' := by
        rw [cast_domain hg r]
        exact hsub hxW
      have hx_f : x ∈ g'.domain (S.factor ⟨(l, β), hmem⟩) :=
        ((S.mem_domain x).mp hxSx).2 ⟨(l, β), hmem⟩
      have hover := g'.overlap r' (S.factor ⟨(l, β), hmem⟩)
        (htag'.trans htagS.symm) ⟨hx_r, hx_f⟩
      have hraw : v (PacketAtom.backgroundRaw l sign
          (PacketLabel.child j (0 : Space j.val) a)) x =
          (S.valuation x).factor (l, β) := by
        calc
          v (PacketAtom.backgroundRaw l sign
              (PacketLabel.child j (0 : Space j.val) a)) x
            = (PacketAtom.backgroundRaw l sign
                (PacketLabel.child j (0 : Space j.val) a)).function.value r x := heq hxW
          _ = g'.value r' x := (cast_value hg r x).symm
          _ = g'.value (S.factor ⟨(l, β), hmem⟩) x := hover
          _ = S.factorValue x ⟨(l, β), hmem⟩ := by
              unfold TaylorRoom.factorValue
              rfl
          _ = (S.valuation x).factor (l, β) := by
              show S.factorValue x ⟨(l, β), hmem⟩ =
                (if h : (l, β) ∈ termFactors (atlasChildTerms l (0 : Space j.val) children) then
                  S.factorValue x ⟨(l, β), h⟩ else 0)
              rw [dite_eq_left hmem]
      exact ⟨hlog, hraw⟩
    rw [backgroundTransition_eval_eq, hparent]
    change _ =
      (C.background sign j l).value (s.background l) x -
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l (0 : Space j.val) children)
    rw [sub_eq_add_neg]
    refine congrArg (fun t => (C.background sign j l).value (s.background l) x + t) ?_
    rw [← neg_one_mul (TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (atlasChildSeries l (0 : Space j.val) children))]
    refine congrArg (fun t => (-1 : ℂ) * t) ?_
    rw [atlasChildSeries_value_eq (S.valuation x) (s.scaleValue j x) l (0 : Space j.val) children]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro a ha
    rcases hchild a ha with ⟨hlog, hraw⟩
    rw [hlog, hraw]
    unfold TaylorSeries.weight CurrentRoom.scaleValue
    rfl
  have hev : ((PacketFormula.backgroundTransition (C := C) l sign j children.toList).eval v) =ᶠ[nhds (T.input z)]
      (fun x => (C.background sign j l).value (s.background l) x -
        TaylorSeries.value (S.valuation x) (s.scaleValue j x)
          (atlasChildSeries l (0 : Space j.val) children)) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact hagree hy
  exact (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hev word).self_of_nhds

/-- The existing uniform background transition supplies its own exact child
room and all-jet identity, with its original numerical estimate. On the owning
fringe obtain current/next band domains, extract actual child domains from
P.evaluation idx and apply exists_pointTaylorRoom. Use exists_band_room and,
for a raw parent, its actual local representative. Apply the matching room-jet
identity, then P.estimate. No new common-domain or requested-growth premise is
introduced and no supplied truncation is replaced.
Source: 04-calculus.tex:101–109,141–158,291–308,315–346. -/
theorem backgroundTransition_exists_room_realization {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ) (H : RateThreshold m) (K : ℝ)
    (P : UniformBackgroundTransition A E l sign j M H K)
    (idx : ι) (hnext : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (A.test idx).admittedRegion H sign j .fringe) :
    ∃ (s : CurrentRoom C sign j)
      (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩
        (atlasChildTerms l (0 : Space j.val) P.truncation.terms)),
      s.lift = (E idx).lift sign j ∧
      S.room.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩ ∧
      (A.test idx).input z ∈ s.domain ∧
      (A.test idx).input z ∈ S.domain ∧
      (∀ word : List (ComplexDerivativeSlot (n + k)),
        (P.evaluation idx).jet word z = complexIndependentJet word
          (fun x => (C.background sign j l).value (s.background l) x -
            TaylorSeries.value (S.valuation x) (s.scaleValue j x)
              (atlasChildSeries l (0 : Space j.val) P.truncation.terms)) ((A.test idx).input z)) ∧
      ∀ word : List (ComplexDerivativeSlot (n + k)), word ∈ Q.derivatives →
        ‖complexIndependentJet word
          (fun x => (C.background sign j l).value (s.background l) x -
            TaylorSeries.value (S.valuation x) (s.scaleValue j x)
              (atlasChildSeries l (0 : Space j.val) P.truncation.terms)) ((A.test idx).input z)‖ ≤
          K * Real.exp (-M * (((A.test idx).geometry.determination sign j).scale j z).re) := by
  let next : Fin m := ⟨j.val + 1, hnext⟩
  let children : Finset ℝ := P.truncation.terms
  have hzj : z ∈ ((A.test idx).geometry.room sign j).domain := hz.1.1
  have hzn : z ∈ ((A.test idx).geometry.room sign next).domain :=
    (A.test idx).geometry.fringe_overlap sign j hnext hz.1
  have hfac : ∀ f ∈ termFactors (atlasChildTerms l (0 : Space j.val) children),
      z ∈ (E idx).backgroundRawDomain f.1 sign ⟨next.castSucc, f.2⟩ := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := atlasChild_factor_of_mem l (0 : Space j.val) hf
    have hzc : z ∈ (E idx).backgroundRawDomain l sign
        (PacketLabel.child j (0 : Space j.val) a) :=
      child_domain_on (E idx) l sign j children.toList (P.evaluation idx) ha hz
    rw [packetLabel_child_castSucc j (0 : Space j.val) a hnext] at hzc
    exact hzc
  obtain ⟨S, hxS, hSlift⟩ := pointTaylor_at (E idx) sign next
    (atlasChildTerms l (0 : Space j.val) children) hzn hfac
  obtain ⟨s, hxs, hslift, -, -⟩ := exists_band_room (E idx) sign j hzj
  have hjet := transition_jet_at (E idx) l sign j children (P.evaluation idx) hnext hz
    s hslift hxs S hSlift hxS
  refine ⟨s, S, hslift, hSlift, hxs, hxS, hjet, ?_⟩
  intro word hw
  rw [← hjet word]
  exact P.estimate idx word hw z hz

end Hilbert16.ExponentialMonomial
