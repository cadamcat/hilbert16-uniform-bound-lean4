import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Tails of germ-equivalent band functions

Source: 04-calculus.tex:101–127,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Two lifted functions with the same germs: every representative of either has,
at each point of its domain, a representative of the other at the same lift whose
value has the same germ there. -/
def LiftedGermEquiv {d : ℕ} (f g : LiftedFunction Tag d) : Prop :=
  (∀ r x, x ∈ g.domain r → ∃ s : RepresentativeAt f (g.tag r) x,
    f.value s.representative =ᶠ[𝓝 x] g.value r) ∧
  ∀ s x, x ∈ f.domain s → ∃ r : RepresentativeAt g (f.tag s) x,
    f.value s =ᶠ[𝓝 x] g.value r.representative

/-! ## Germs of independent jets -/

private theorem complexIndependentJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

private theorem exists_open_eqOn {X : Type*} [TopologicalSpace X] {Y : Type*}
    {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ EqOn f g U := by
  obtain ⟨U, hsub, hU, hxU⟩ := mem_nhds_iff.mp h
  exact ⟨U, hU, hxU, fun y hy => hsub hy⟩

private theorem exists_open_eqOn_domain {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {D : Set (ComplexSpace d)} (hD : IsOpen D) (hx : x ∈ D)
    (hev : f =ᶠ[𝓝 x] g) :
    ∃ U : Set (ComplexSpace d), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ EqOn f g U := by
  obtain ⟨U, hU, hxU, hEq⟩ := exists_open_eqOn hev
  exact ⟨U ∩ D, hU.inter hD, ⟨hxU, hx⟩, inter_subset_right, fun y hy => hEq hy.1⟩

private theorem complexIndependentJet_eqOn_open {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hEq : EqOn f g U) {x : ComplexSpace d}
    (hx : x ∈ U) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f x = complexIndependentJet word g x :=
  (complexIndependentJet_eventuallyEq
    (by filter_upwards [hU.mem_nhds hx] with y hy using hEq hy) word).self_of_nhds

private theorem input_continuousAt {R : PacketRequest m n k b} (T : PacketTest F n b R)
    {z : ℂ} (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
    ContinuousAt T.input z := by
  have ho : ContinuousAt T.ordinary.value z :=
    T.ordinary.holomorphic.continuousOn.continuousAt (T.ordinary.domain_open.mem_nhds hord)
  have hf : ContinuousAt T.path.freeLog z :=
    T.path.freeLog_analytic.continuousOn.continuousAt (T.path.domain_open.mem_nhds hpath)
  refine continuousAt_pi.mpr ?_
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [PacketTest.input, Fin.append_left, Function.comp_def] using
      ((continuous_apply i).continuousAt.comp ho)
  · intro i
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using
      (Complex.continuous_exp.continuousAt.comp ((continuous_apply i).continuousAt.comp hf))

/-- An evaluation of `gold` is an evaluation of a germ-equivalent `gnew` on any
subdomain where the test input is continuous. The jets are copied: at each path
point the input lies in one chart of `gnew` whose germ matches the old chart. -/
private def germTransportEval {gold gnew : LiftedFunction Tag (n + k)}
    (hg : LiftedGermEquiv gold gnew) {input : ℂ → ComplexSpace (n + k)} {D : Set ℂ}
    (L : LiftedEvaluation gold D input) (D' : Set ℂ) (hD' : D' ⊆ D)
    (hcont : ∀ z ∈ D', ContinuousAt input z) : LiftedEvaluation gnew D' input where
  lift := L.lift
  jet := L.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hlocal⟩ := L.locally_represented z (hD' hz)
    have hxdom : input z ∈ gold.domain r := (hlocal z ⟨hzW, hD' hz⟩).1
    obtain ⟨s, hev⟩ := hg.2 r (input z) hxdom
    obtain ⟨U, hU, hxU, hUsub, hEq⟩ :=
      exists_open_eqOn_domain (gnew.domain_open s.representative) s.contains hev
    obtain ⟨W0, hW0sub, hW0, hzW0⟩ :=
      mem_nhds_iff.mp ((hcont z hz).preimage_mem_nhds (hU.mem_nhds hxU))
    refine ⟨W ∩ W0, s.representative, hW.inter hW0, ⟨hzW, hzW0⟩, s.same_lift.trans htag, ?_⟩
    intro w hw
    have hinU : input w ∈ U := hW0sub hw.1.2
    refine ⟨hUsub hinU, fun word => ?_⟩
    exact ((hlocal w ⟨hw.1.1, hD' hw.2⟩).2 word).trans
      (complexIndependentJet_eqOn_open hU hEq hinU word)

/-! ## Replacing the root label -/

private def rootLabel (p : Fin m) (π : Space p.val) : PacketLabel m := ⟨p.castSucc, π⟩

private theorem rootLabel_level (p : Fin m) (π : Space p.val) :
    (rootLabel p π).1.val = p.val := rfl

private theorem rootLabel_ne_packetRoot {p : Fin m} {π : Space p.val} (hp : 0 < p.val) :
    rootLabel p π ≠ PacketLabel.root m := by
  intro heq
  have hL : (rootLabel p π).1.val = p.val := rfl
  have hR : (PacketLabel.root m).1.val = 0 := rfl
  have hE : (rootLabel p π).1.val = (PacketLabel.root m).1.val :=
    congrArg (fun l : PacketLabel m => l.1.val) heq
  rw [hL, hR] at hE
  omega

private theorem rootLabel_ne_leaf {p : Fin m} {π : Space p.val} (ν : Space m) :
    rootLabel p π ≠ PacketLabel.leaf m ν := by
  intro heq
  have hL : (rootLabel p π).1.val = p.val := rfl
  have hR : (PacketLabel.leaf m ν).1.val = m := rfl
  have hE : (rootLabel p π).1.val = (PacketLabel.leaf m ν).1.val :=
    congrArg (fun l : PacketLabel m => l.1.val) heq
  rw [hL, hR] at hE
  have hlt : p.val < m := p.isLt
  omega

private theorem child_level (j : Fin m) (α : Space j.val) (a : ℝ) :
    (PacketLabel.child j α a).1.val = j.val + 1 := rfl

private theorem child_ne_root {p j : Fin m} {π : Space p.val} {α : Space j.val} {a : ℝ}
    (h : p.val ≤ j.val) : PacketLabel.child j α a ≠ rootLabel p π := by
  intro heq
  have hL : (PacketLabel.child j α a).1.val = j.val + 1 := rfl
  have hR : (rootLabel p π).1.val = p.val := rfl
  have hE : (PacketLabel.child j α a).1.val = (rootLabel p π).1.val :=
    congrArg (fun l : PacketLabel m => l.1.val) heq
  rw [hL, hR] at hE
  omega

private theorem representative_transport {d : ℕ} {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂)
    (r : g₂.Representative) :
    ∃ r' : g₁.Representative, g₁.tag r' = g₂.tag r ∧ g₁.domain r' = g₂.domain r ∧
      ∀ x, g₁.value r' x = g₂.value r x := by
  cases h
  exact ⟨r, rfl, rfl, fun _ => rfl⟩

private theorem independentBefore_of_eq {g₁ g₂ : LiftedFunction Tag (n + k)} (h : g₁ = g₂)
    (node : Fin k → ℕ) (depth : ℕ) (hg : g₁.IndependentBefore node depth) :
    g₂.IndependentBefore node depth := by
  cases h
  exact hg

private theorem localPacketFormula_of_eq {C : PacketCore Tag F n b}
    {g₁ g₂ : LiftedFunction Tag (n + k)} {f : PacketFormula C} (h : g₁ = g₂)
    (hf : LocalPacketFormula C g₂ f) : LocalPacketFormula C g₁ f := by
  cases h
  exact hf

open Classical in
private def congrRaw (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (g' : Bool → LiftedFunction Tag (n + k)) :
    Bool → PacketLabel m → LiftedFunction Tag (n + k) :=
  fun sign α => if α = rootLabel p π then g' sign else V.raw sign α

private theorem congrRaw_eq {V : PacketAtlas Tag F n b} {p : Fin m} {π : Space p.val}
    {g' : Bool → LiftedFunction Tag (n + k)} {sign : Bool} {α : PacketLabel m}
    (h : α = rootLabel p π) : congrRaw V p π g' sign α = g' sign := by
  classical
  simp only [congrRaw]
  rw [if_pos h]

private theorem congrRaw_ne {V : PacketAtlas Tag F n b} {p : Fin m} {π : Space p.val}
    {g' : Bool → LiftedFunction Tag (n + k)} {sign : Bool} {α : PacketLabel m}
    (h : α ≠ rootLabel p π) : congrRaw V p π g' sign α = V.raw sign α := by
  classical
  simp only [congrRaw]
  rw [if_neg h]

private def congrAtlas {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val) :
    PacketAtlas Tag F n b where
  tree := T.atlas.tree
  raw := congrRaw T.atlas p π g'
  raw_independent := by
    intro sign α
    classical
    by_cases h : α = rootLabel p π
    · rw [show α.1.val = p.val by rw [h]; rfl]
      exact independentBefore_of_eq (congrRaw_eq (V := T.atlas) (g' := g') h).symm
        (fun l => (F.freeNode l).val) p.val (hind sign)
    · exact independentBefore_of_eq (congrRaw_ne (V := T.atlas) (g' := g') h).symm
        (fun l => (F.freeNode l).val) α.1.val (T.atlas.raw_independent sign α)
  central := T.atlas.central
  central_holomorphic := T.atlas.central_holomorphic
  root_coverage := by
    intro sign r x hx
    obtain ⟨r', htag, hdom, _⟩ := representative_transport
      (congrRaw_ne (V := T.atlas) (p := p) (π := π) (g' := g')
        (sign := sign) (rootLabel_ne_packetRoot hp).symm).symm r
    have hx' : x ∈ (T.atlas.raw sign (PacketLabel.root m)).domain r' := by
      rw [hdom]; exact hx
    obtain ⟨s⟩ := T.atlas.root_coverage sign r' x hx'
    exact ⟨{ representative := s.representative, contains := s.contains,
             same_lift := by rw [s.same_lift, htag] }⟩
  root_identity := by
    intro sign lift x r s
    obtain ⟨r', htag, hdom, hval⟩ := representative_transport
      (congrRaw_ne (V := T.atlas) (p := p) (π := π) (g' := g')
        (sign := sign) (rootLabel_ne_packetRoot hp).symm).symm r.representative
    have h := T.atlas.root_identity sign lift x
      ⟨r', by rw [hdom]; exact r.contains, by rw [htag]; exact r.same_lift⟩ s
    unfold RepresentativeAt.value at h ⊢
    rw [(hval x).symm]
    exact h
  coefficient := T.atlas.coefficient
  terminal_identity := by
    intro sign ν r x hx hxc
    obtain ⟨r', _, hdom, hval⟩ := representative_transport
      (congrRaw_ne (V := T.atlas) (p := p) (π := π) (g' := g')
        (sign := sign) ((rootLabel_ne_leaf (p := p) (π := π) ν).symm)).symm r
    have hx' : x ∈ (T.atlas.raw sign (PacketLabel.leaf m ν)).domain r' := by
      rw [hdom]; exact hx
    rw [show (congrRaw T.atlas p π g' sign (PacketLabel.leaf m ν)).value r x =
      (T.atlas.raw sign (PacketLabel.leaf m ν)).value r' x from (hval x).symm]
    exact T.atlas.terminal_identity sign ν r' x hx' hxc
  absent_raw := by
    intro sign j α a ha r x hx
    classical
    by_cases hlab : PacketLabel.child j α a = rootLabel p π
    · have hnew := congrRaw_eq (V := T.atlas) (g' := g') (sign := sign)
        (α := PacketLabel.child j α a) hlab
      obtain ⟨rG, _, hdomG, hvalG⟩ := representative_transport hnew.symm r
      have hxG : x ∈ (g' sign).domain rG := by rw [hdomG]; exact hx
      obtain ⟨s, hev⟩ := (hg sign).1 rG x hxG
      have hpoint : (g sign).value s.representative x = (g' sign).value rG x :=
        hev.self_of_nhds
      have hold : T.atlas.raw sign (PacketLabel.child j α a) = g sign := by
        rw [hlab]; exact T.root_eq sign
      obtain ⟨rOld, _, hdomO, hvalO⟩ := representative_transport hold s.representative
      have hxOld : x ∈ (T.atlas.raw sign (PacketLabel.child j α a)).domain rOld := by
        rw [hdomO]; exact s.contains
      have hzero := T.atlas.absent_raw sign j α a ha rOld x hxOld
      rw [show (congrRaw T.atlas p π g' sign (PacketLabel.child j α a)).value r x =
        (g' sign).value rG x from (hvalG x).symm]
      rw [← hpoint, ← hvalO x]
      exact hzero
    · obtain ⟨r', _, hdom', hval'⟩ := representative_transport
        (congrRaw_ne (V := T.atlas) (g' := g') (sign := sign)
          (α := PacketLabel.child j α a) hlab).symm r
      have hx' : x ∈ (T.atlas.raw sign (PacketLabel.child j α a)).domain r' := by
        rw [hdom']; exact hx
      rw [show (congrRaw T.atlas p π g' sign (PacketLabel.child j α a)).value r x =
        (T.atlas.raw sign (PacketLabel.child j α a)).value r' x from (hval' x).symm]
      exact T.atlas.absent_raw sign j α a ha r' x hx'

private theorem congrAtlas_raw_eq {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {sign : Bool} {α : PacketLabel m} (h : α = rootLabel p π) :
    (congrAtlas T hp hg hind).raw sign α = g' sign := by
  simp only [congrAtlas]
  exact congrRaw_eq h

private theorem congrAtlas_raw_ne {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {sign : Bool} {α : PacketLabel m} (h : α ≠ rootLabel p π) :
    (congrAtlas T hp hg hind).raw sign α = T.atlas.raw sign α := by
  simp only [congrAtlas]
  exact congrRaw_ne h

private theorem congrAtlas_tree {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val} :
    (congrAtlas T hp hg hind).tree = T.atlas.tree := rfl

/-! ## Evaluations -/

private def rootDomain {R : PacketRequest m n k b} (D : Set ℂ) (T : PacketTest F n b R) :
    Set ℂ :=
  D ∩ T.ordinary.domain ∩ T.path.domain

private theorem rootDomain_source {R : PacketRequest m n k b} {D : Set ℂ}
    {T : PacketTest F n b R} {z : ℂ} (hz : z ∈ rootDomain D T) : z ∈ D :=
  hz.1.1

private theorem rootDomain_ordinary {R : PacketRequest m n k b} {D : Set ℂ}
    {T : PacketTest F n b R} {z : ℂ} (hz : z ∈ rootDomain D T) : z ∈ T.ordinary.domain :=
  hz.1.2

private theorem rootDomain_path {R : PacketRequest m n k b} {D : Set ℂ}
    {T : PacketTest F n b R} {z : ℂ} (hz : z ∈ rootDomain D T) : z ∈ T.path.domain :=
  hz.2

open Classical in
private def congrDomain {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) {R : PacketRequest m n k b}
    (hR : PrefixTailRequest p π R) {W : PacketRequest m n k b}
    (hW : (T.demand R hR).Refines W) {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if α = rootLabel p π then
    rootDomain ((T.evaluate R hR W hW Tt E).domain sign α) Tt
  else
    (T.evaluate R hR W hW Tt E).domain sign α

private theorem congrDomain_eq {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {R : PacketRequest m n k b}
    {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : α = rootLabel p π) :
    congrDomain T hR hW (Tt := Tt) (E := E) sign α =
      rootDomain ((T.evaluate R hR W hW Tt E).domain sign α) Tt := by
  classical
  simp only [congrDomain]
  rw [if_pos h]

private theorem congrDomain_ne {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {R : PacketRequest m n k b}
    {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} (h : α ≠ rootLabel p π) :
    congrDomain T hR hW (Tt := Tt) (E := E) sign α =
      (T.evaluate R hR W hW Tt E).domain sign α := by
  classical
  simp only [congrDomain]
  rw [if_neg h]

private theorem congrDomain_subset {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {R : PacketRequest m n k b}
    {hR : PrefixTailRequest p π R} {W : PacketRequest m n k b}
    {hW : (T.demand R hR).Refines W} {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt}
    {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hz : z ∈ congrDomain T hR hW (Tt := Tt) (E := E) sign α) :
    z ∈ (T.evaluate R hR W hW Tt E).domain sign α := by
  classical
  by_cases h : α = rootLabel p π
  · rw [congrDomain_eq h] at hz
    exact rootDomain_source hz
  · rwa [congrDomain_ne h] at hz

private def castEvalD {g₁ g₂ : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} (hg : g₂ = g₁) (hD : D₂ = D₁)
    (L : LiftedEvaluation g₁ D₁ input) : LiftedEvaluation g₂ D₂ input where
  lift := L.lift
  jet := L.jet
  locally_represented := by
    intro z hz
    rw [hD] at hz
    obtain ⟨W, r, hopen, hzW, htag, hjet⟩ := L.locally_represented z hz
    obtain ⟨r', htag', hdom', hval'⟩ := representative_transport hg r
    refine ⟨W, r', hopen, hzW, ?_, ?_⟩
    · rw [htag', htag]
    · intro w hw
      rw [hD] at hw
      refine ⟨by rw [hdom']; exact (hjet w hw).1, fun word => ?_⟩
      rw [show g₂.value r' = g₁.value r from funext hval']
      exact (hjet w hw).2 word

open Classical in
private def congrRawEval {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} (hW : (T.demand R hR).Refines W)
    {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt} (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation ((congrAtlas T hp hg hind).raw sign α)
      (congrDomain T hR hW (Tt := Tt) (E := E) sign α) Tt.input :=
  if h : α = rootLabel p π then
    castEvalD (congrAtlas_raw_eq (T := T) (hp := hp) (hg := hg) (hind := hind) h) rfl
      (germTransportEval (hg sign)
        (castEvalD (show g sign = T.atlas.raw sign α by rw [h]; exact (T.root_eq sign).symm) rfl
          ((T.evaluate R hR W hW Tt E).raw sign α))
        (congrDomain T hR hW (Tt := Tt) (E := E) sign α)
        (fun _ hz => congrDomain_subset (T := T) (hR := hR) (hW := hW) (Tt := Tt) (E := E) hz)
        (fun z hz => by
          have hzR : z ∈ rootDomain ((T.evaluate R hR W hW Tt E).domain sign α) Tt := by
            rw [← congrDomain_eq (T := T) (hR := hR) (hW := hW) (Tt := Tt) (E := E) h]
            exact hz
          exact input_continuousAt Tt (rootDomain_ordinary hzR) (rootDomain_path hzR)))
  else
    castEvalD (congrAtlas_raw_ne (T := T) (hp := hp) (hg := hg) (hind := hind) h)
      (congrDomain_ne (T := T) (hR := hR) (hW := hW) (Tt := Tt) (E := E) h)
      ((T.evaluate R hR W hW Tt E).raw sign α)

open Classical in
private theorem congrRawEval_jet {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R}
    {W : PacketRequest m n k b} {hW : (T.demand R hR).Refines W}
    {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt} {sign : Bool} {α : PacketLabel m} :
    (congrRawEval T hp hg hind hR hW (Tt := Tt) (E := E) sign α).jet =
      ((T.evaluate R hR W hW Tt E).raw sign α).jet := by
  unfold congrRawEval
  split_ifs <;> rfl

private theorem congrRawEval_lift {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R}
    {W : PacketRequest m n k b} {hW : (T.demand R hR).Refines W}
    {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt} {sign : Bool} {α : PacketLabel m} :
    (congrRawEval T hp hg hind hR hW (Tt := Tt) (E := E) sign α).lift =
      ((T.evaluate R hR W hW Tt E).raw sign α).lift := by
  unfold congrRawEval
  split_ifs <;> rfl

private theorem room_subset_testDomain {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain ⊆ T.ordinary.domain ∩ T.path.domain := by
  intro z hz
  exact ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign j hz⟩

private theorem mainDemand_testDomain {R S : PacketRequest m n k b}
    {T : PacketTest F n b R} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (h : T.MainDemandAt S sign α z) : z ∈ T.ordinary.domain ∩ T.path.domain := by
  rcases h with ⟨j, _, _, _, hz⟩ | ⟨u, _, _, _, _, _, hz⟩
  · exact room_subset_testDomain T sign j hz.1
  · exact room_subset_testDomain T u.sign u.owner (T.ownerRegion_subset_domain _ _ _ hz)

/-- Keeping the same lifted germs retains the chosen interval and the actual tail domains.
See 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,95–109,356–402. -/
private def congrEval {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : PacketRequest m n k b) (hW : (T.demand R hR).Refines W)
    (Tt : PacketTest F n b W) (E : PacketEvaluation C Tt) :
    TailEvalOn (tailRequested p π R) (congrAtlas T hp hg hind) E where
  room := (T.evaluate R hR W hW Tt E).room
  coverageThreshold := (T.evaluate R hR W hW Tt E).coverageThreshold
  coverage_ready := (T.evaluate R hR W hW Tt E).coverage_ready
  domain := congrDomain T hR hW (Tt := Tt) (E := E)
  domain_open := fun sign α => by
    unfold congrDomain
    split_ifs
    · exact (((T.evaluate R hR W hW Tt E).domain_open sign α).inter Tt.ordinary.domain_open).inter
        Tt.path.domain_open
    · exact (T.evaluate R hR W hW Tt E).domain_open sign α
  terminal_lift := by
    intro sign ν
    -- `PacketLabel.leaf m ν ≠ rootLabel p π` (`rootLabel_ne_leaf`), so this raw
    -- reuses the input evaluation and `congrRawEval` keeps its lift.
    rw [congrRawEval_lift (T := T) (hp := hp) (hg := hg) (hind := hind)
      (hR := hR) (hW := hW) (Tt := Tt) (E := E) (sign := sign)
      (α := PacketLabel.leaf m ν)]
    exact (T.evaluate R hR W hW Tt E).terminal_lift sign ν
  raw := congrRawEval T hp hg hind hR hW (Tt := Tt) (E := E)
  lift := by
    intro sign j α
    rw [congrRawEval_lift (T := T) (hp := hp) (hg := hg) (hind := hind)
      (hR := hR) (hW := hW) (Tt := Tt) (E := E) (sign := sign) (α := ⟨j.castSucc, α⟩)]
    exact (T.evaluate R hR W hW Tt E).lift sign j α
  requested := by
    intro sign j α hα
    classical
    by_cases h : (⟨j.castSucc, α⟩ : PacketLabel m) = rootLabel p π
    · rw [congrDomain_eq (T := T) (hR := hR) (hW := hW) (Tt := Tt) (E := E) h]
      intro z hz
      have hzT := (Tt.ownerRegion_onTail_subset (T.evaluate R hR W hW Tt E).room
        sign j .band hz.1).1
      exact ⟨⟨(T.evaluate R hR W hW Tt E).requested sign j α hα hz,
        (room_subset_testDomain Tt sign j hzT).1⟩, (room_subset_testDomain Tt sign j hzT).2⟩
    · rw [congrDomain_ne (T := T) (hR := hR) (hW := hW) (Tt := Tt) (E := E) h]
      exact (T.evaluate R hR W hW Tt E).requested sign j α hα
  domain_uses := by
    intro u hu hbg hguard
    classical
    by_cases h : u.label = rootLabel p π
    · rw [congrDomain_eq (T := T) (hR := hR) (hW := hW) (Tt := Tt) (E := E) h]
      intro z hz
      have hzT := Tt.ownerRegion_subset_domain u.sign u.owner u.region
        (Tt.ownerRegion_onTail_subset (T.evaluate R hR W hW Tt E).room _ _ _ hz.1)
      exact ⟨⟨(T.evaluate R hR W hW Tt E).domain_uses u hu hbg hguard hz,
        (room_subset_testDomain Tt u.sign u.owner
          hzT).1⟩,
          (room_subset_testDomain Tt u.sign u.owner
            hzT).2⟩
    · rw [congrDomain_ne (T := T) (hR := hR) (hW := hW) (Tt := Tt) (E := E) h]
      exact (T.evaluate R hR W hW Tt E).domain_uses u hu hbg hguard

private theorem congrEval_jet {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R}
    {W : PacketRequest m n k b} {hW : (T.demand R hR).Refines W}
    {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt} {sign : Bool} {α : PacketLabel m}
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((congrEval T hp hg hind R hR W hW Tt E).raw sign α).jet word z =
      ((T.evaluate R hR W hW Tt E).raw sign α).jet word z := by
  unfold congrEval
  rw [congrRawEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind)
    (hR := hR) (hW := hW) (Tt := Tt) (E := E) (sign := sign) (α := α)]

private theorem congrEval_lift {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    {T : PacketTailCore C D p π g} {hp : 0 < p.val}
    {hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign)}
    {hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val}
    {R : PacketRequest m n k b} {hR : PrefixTailRequest p π R}
    {W : PacketRequest m n k b} {hW : (T.demand R hR).Refines W}
    {Tt : PacketTest F n b W} {E : PacketEvaluation C Tt} {sign : Bool} {α : PacketLabel m} :
    ((congrEval T hp hg hind R hR W hW Tt E).raw sign α).lift =
      ((T.evaluate R hR W hW Tt E).raw sign α).lift :=
  congrRawEval_lift (T := T) (hp := hp) (hg := hg) (hind := hind)
    (hR := hR) (hW := hW) (Tt := Tt) (E := E) (sign := sign) (α := α)

private theorem liftedDefect_congr {g₁ g₂ : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} {L₁ : LiftedEvaluation g₁ D₁ input}
    {L₂ : LiftedEvaluation g₂ D₂ input} (hjet : ∀ w z, L₁.jet w z = L₂.jet w z)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (z : ℂ) : liftedDefect L₁ word direction z = liftedDefect L₂ word direction z := by
  have h : L₁.jet = L₂.jet := funext fun w => funext fun z => hjet w z
  cases direction with
  | independent j => simp only [liftedDefect, h]
  | path => simp only [liftedDefect, h]

/-! ## Transitions and bounds -/

private def congrTransition {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} (hW : (T.demand R hR).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    {t : TransitionRequest m} (ht : t ∈ (tailRequested p π R).transitions)
    {H : RateThreshold m} {Kd : ℝ}
    (OT : TailTransitionOn (tailRequested p π R) T.atlas A E
      (fun a => T.evaluate R hR W hW (A.test a) (E a)) t H Kd) :
    TailTransitionOn (tailRequested p π R) (congrAtlas T hp hg hind) A E
      (fun a => congrEval T hp hg hind R hR W hW (A.test a) (E a)) t H Kd where
  truncation := OT.truncation
  truncation_terms := OT.truncation_terms
  remainder := OT.remainder
  estimate := OT.estimate
  local_remainder := by
    intro i z hz
    obtain ⟨Ws, parent, child, rate, hopen, hmem, hdomP, htagP, hchild, hlog, hlogtag, hrem⟩ :=
      OT.local_remainder i z hz
    have htR : t ∈ R.transitions := by simpa [tailRequested] using ht
    have hband : p.val ≤ t.band.val := (hR.2 t htR).1
    have hchildNe : ∀ a : OT.truncation.terms,
        PacketLabel.child t.band t.prefixValues a.val ≠ rootLabel p π :=
      fun a => child_ne_root (p := p) (π := π) hband
    choose childN htagC hdomC hvalC using fun a =>
      representative_transport
        (congrAtlas_raw_ne (T := T) (hp := hp) (hg := hg) (hind := hind)
          (sign := t.sign) (hchildNe a)) (child a)
    classical
    by_cases hparent : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) = rootLabel p π
    · have hrawOld : T.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ = g t.sign := by
        rw [hparent]; exact T.root_eq t.sign
      obtain ⟨parent0, htag0, hdom0, hval0⟩ := representative_transport hrawOld.symm parent
      have hx0 : (A.test i).input z ∈ (g t.sign).domain parent0 := by
        rw [hdom0]; exact hdomP hmem
      obtain ⟨parent', hev⟩ := (hg t.sign).2 parent0 ((A.test i).input z) hx0
      have hrawNew : (congrAtlas T hp hg hind).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
          g' t.sign := by
        rw [hparent]
        exact congrAtlas_raw_eq (T := T) (hp := hp) (hg := hg) (hind := hind) rfl
      obtain ⟨parentN, htagN, hdomN, hvalN⟩ :=
        representative_transport hrawNew parent'.representative
      obtain ⟨U, hU, hxU, hUsub, hEq⟩ := exists_open_eqOn_domain
        ((g' t.sign).domain_open parent'.representative) parent'.contains hev
      refine ⟨Ws ∩ U, parentN, childN, rate, hopen.inter hU, ⟨hmem, hxU⟩, ?_, ?_, ?_, ?_,
        hlogtag, ?_⟩
      · intro y hy
        rw [hdomN]
        exact hUsub hy.2
      · rw [htagN, parent'.same_lift, htag0]
        exact htagP
      · intro a
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [hdomC a]
          exact (hchild a).1 hy.1
        · rw [htagC a, (hchild a).2]
          exact (congrEval_lift (T := T) (hp := hp) (hg := hg) (hind := hind) (R := R)
            (hR := hR) (W := W) (hW := hW) (Tt := A.test i) (E := E i) (sign := t.sign)
            (α := PacketLabel.child t.band t.prefixValues a.val)).symm
      · intro y hy
        exact hlog hy.1
      · intro word
        have hfun :
            (fun x =>
              ((congrAtlas T hp hg hind).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value
                  parentN x -
                ∑ a : OT.truncation.terms,
                  Complex.exp (-(a.val : ℂ) *
                    Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                    ((congrAtlas T hp hg hind).raw t.sign
                      (PacketLabel.child t.band t.prefixValues a.val)).value (childN a) x) =ᶠ[𝓝
              ((A.test i).input z)]
            (fun x =>
              (T.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x -
                ∑ a : OT.truncation.terms,
                  Complex.exp (-(a.val : ℂ) *
                    Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                    (T.atlas.raw t.sign
                      (PacketLabel.child t.band t.prefixValues a.val)).value (child a) x) := by
          filter_upwards [hU.mem_nhds hxU] with y hy
          rw [hvalN y, ← hEq hy, hval0 y]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro a _
          rw [hvalC a y]
        exact (hrem word).trans (complexIndependentJet_eventuallyEq hfun word).self_of_nhds.symm
    · obtain ⟨parentN, htagN, hdomN, hvalN⟩ :=
        representative_transport
          (congrAtlas_raw_ne (T := T) (hp := hp) (hg := hg) (hind := hind)
            (sign := t.sign) hparent) parent
      refine ⟨Ws, parentN, childN, rate, hopen, hmem, ?_, ?_, ?_, hlog, hlogtag, ?_⟩
      · intro y hy
        rw [hdomN]
        exact hdomP hy
      · rw [htagN]
        exact htagP
      · intro a
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [hdomC a]
          exact (hchild a).1 hy
        · rw [htagC a, (hchild a).2]
          exact (congrEval_lift (T := T) (hp := hp) (hg := hg) (hind := hind) (R := R)
            (hR := hR) (W := W) (hW := hW) (Tt := A.test i) (E := E i) (sign := t.sign)
            (α := PacketLabel.child t.band t.prefixValues a.val)).symm
      · intro word
        have hfun :
            (fun x =>
              ((congrAtlas T hp hg hind).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value
                  parentN x -
                ∑ a : OT.truncation.terms,
                  Complex.exp (-(a.val : ℂ) *
                    Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                    ((congrAtlas T hp hg hind).raw t.sign
                      (PacketLabel.child t.band t.prefixValues a.val)).value (childN a) x) =
            (fun x =>
              (T.atlas.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value parent x -
                ∑ a : OT.truncation.terms,
                  Complex.exp (-(a.val : ℂ) *
                    Complex.exp ((C.logarithm t.sign t.band t.band).value rate x)) *
                    (T.atlas.raw t.sign
                      (PacketLabel.child t.band t.prefixValues a.val)).value (child a) x) := by
          funext y
          rw [hvalN y]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro a _
          rw [hvalC a y]
        rw [hfun]
        exact hrem word

private def congrBounds {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} (hW : (T.demand R hR).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a))) :
    TailBoundsOn (tailRequested p π R) (congrAtlas T hp hg hind) A E B
      (fun a => congrEval T hp hg hind R hR W hW (A.test a) (E a)) where
  constant := TB.constant
  constant_positive := TB.constant_positive
  threshold := TB.threshold
  threshold_expressions := TB.threshold_expressions
  threshold_base := TB.threshold_base
  cap_control := TB.cap_control
  coverage := by
    intro i sign α z hw hd
    have old := TB.coverage i sign α z hw hd
    change z ∈ congrDomain T hR hW (Tt := A.test i) (E := E i) sign α
    by_cases h : α = rootLabel p π
    · rw [congrDomain_eq h]
      have hdom := mainDemand_testDomain hd
      exact ⟨⟨old, hdom.1⟩, hdom.2⟩
    · rw [congrDomain_ne h]
      exact old
  growth := by
    intro i sign j α word hw z hz
    rw [congrEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind) (hR := hR) (hW := hW)
      (Tt := A.test i) (E := E i) (sign := sign) (α := ⟨j.castSucc, α⟩) word z]
    exact TB.growth i sign j α word hw z hz
  side_growth := by
    intro i sign j α word hw z hz hr
    rw [congrEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind) (hR := hR) (hW := hW)
      (Tt := A.test i) (E := E i) (sign := sign) (α := ⟨j.castSucc, α⟩) word z]
    exact TB.side_growth i sign j α word hw z hz hr
  safe_columns := by
    intro i u col sign j α word hw z hz hr
    rw [congrEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind) (hR := hR) (hW := hW)
      (Tt := A.test i) (E := E i) (sign := sign) (α := ⟨j.castSucc, α⟩) word z]
    exact TB.safe_columns i u col sign j α word hw z hz hr
  sourceCount := TB.sourceCount
  sourcePrecision := TB.sourcePrecision
  sourcePrecision_positive := TB.sourcePrecision_positive
  sources := fun i sign j α hα word hw direction =>
    { count := (TB.sources i sign j α hα word hw direction).count
      cutoff := (TB.sources i sign j α hα word hw direction).cutoff
      source := (TB.sources i sign j α hα word hw direction).source
      domain := by
        classical
        change _ ⊆
          congrDomain T hR hW (Tt := A.test i) (E := E i) sign ⟨j.castSucc, α⟩
        by_cases h : (⟨j.castSucc, α⟩ : PacketLabel m) = rootLabel p π
        · rw [congrDomain_eq (T := T) (hR := hR) (hW := hW) (Tt := A.test i) (E := E i) h]
          intro z hz
          have hzT := ((A.test i).ownerRegion_onTail_subset
            (T.evaluate R hR W hW (A.test i) (E i)).room sign j .band hz.1.1).1
          exact ⟨⟨(TB.sources i sign j α hα word hw direction).domain hz,
            (room_subset_testDomain (A.test i) sign j hzT).1⟩,
            (room_subset_testDomain (A.test i) sign j hzT).2⟩
        · rw [congrDomain_ne (T := T) (hR := hR) (hW := hW) (Tt := A.test i) (E := E i) h]
          exact (TB.sources i sign j α hα word hw direction).domain
      exact_sum := by
        intro z hz
        rw [liftedDefect_congr (fun w y =>
          congrEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind) (hR := hR) (hW := hW)
            (Tt := A.test i) (E := E i) (sign := sign) (α := ⟨j.castSucc, α⟩) w y)]
        exact (TB.sources i sign j α hα word hw direction).exact_sum z hz
      root_count := (TB.sources i sign j α hα word hw direction).root_count }
  source_count := fun i sign j α ha word hw direction =>
    TB.source_count i sign j α ha word hw direction
  source_precision := fun i sign j α ha word hw direction q =>
    TB.source_precision i sign j α ha word hw direction q
  source_prefactor := fun i sign j α ha word hw direction q =>
    TB.source_prefactor i sign j α ha word hw direction q
  source_cost := fun i sign j α ha word hw direction q =>
    TB.source_cost i sign j α ha word hw direction q
  lossFactor := TB.lossFactor
  lossFactor_nonnegative := TB.lossFactor_nonnegative
  lossOffset := TB.lossOffset
  lossOffset_nonnegative := TB.lossOffset_nonnegative
  losses := by
    intro eta c hEta hc i sign j z U hz hLC hsc sign' α hα word hw hzdl
    rw [congrEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind) (hR := hR) (hW := hW)
      (Tt := A.test i) (E := E i) (sign := sign') (α := α) word z]
    apply TB.losses eta c hEta hc i sign j z U hz hLC hsc sign' α hα word hw
    unfold TailEvalOn.lossDomain at hzdl ⊢
    split_ifs at hzdl ⊢
    · exact ⟨hzdl.1, congrDomain_subset (T := T) (hR := hR) (hW := hW)
        (Tt := A.test i) (E := E i) hzdl.2⟩
    · exact congrDomain_subset (T := T) (hR := hR) (hW := hW)
        (Tt := A.test i) (E := E i) hzdl
  join_losses := by
    intro eta c hEta hc i j z hJC sign l α hjl hα word hw hz hzd
    have hzdOld : z ∈ (T.evaluate R hR W hW (A.test i) (E i)).domain sign ⟨l.castSucc, α⟩ :=
      congrDomain_subset (T := T) (hR := hR) (hW := hW) (Tt := A.test i) (E := E i)
        (sign := sign) (α := ⟨l.castSucc, α⟩) (by simpa [congrEval] using hzd)
    rw [congrEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind) (hR := hR) (hW := hW)
      (Tt := A.test i) (E := E i) (sign := sign) (α := ⟨l.castSucc, α⟩) word z]
    exact TB.join_losses eta c hEta hc i j z hJC sign l α hjl hα word hw hz hzdOld
  transitionThreshold := TB.transitionThreshold
  transitionThreshold_expressions := TB.transitionThreshold_expressions
  transitionConstant := TB.transitionConstant
  transition := fun t ht =>
    congrTransition T hp hg hind hR hW A E ht (TB.transition t ht)

/-- Forgetting demands of the test does not change the domains of the congruent tail's
evaluation. Source: 04-calculus.tex:93–109,356–390. -/
theorem congrEval_weaken {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W W' : PacketRequest m n k b)
    (hW : (T.demand R hR).Refines W) (hW' : (T.demand R hR).Refines W') (h : W.Refines W') (hB : W.backstep = W'.backstep)
    (Tt : PacketTest F n b W') (E : PacketEvaluation C Tt) :
    (congrEval T hp hg hind R hR W hW (Tt.weaken h) (E.weaken h)).domain =
      (congrEval T hp hg hind R hR W' hW' Tt E).domain := by
  funext sign α
  change congrDomain T hR hW (Tt := Tt.weaken h) (E := E.weaken h) sign α =
    congrDomain T hR hW' (Tt := Tt) (E := E) sign α
  unfold congrDomain
  split_ifs with hα
  · rw [T.evaluate_weaken R hR W W' hW hW' h hB Tt E]
    rfl
  · rw [T.evaluate_weaken R hR W W' hW hW' h hB Tt E]

private def congrTail {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f) :
    PacketTailCore C D p π g' where
  atlas := congrAtlas T hp hg hind
  root_eq := fun sign =>
    congrAtlas_raw_eq (T := T) (hp := hp) (hg := hg) (hind := hind) (α := ⟨p.castSucc, π⟩) rfl
  prefix_support := fun sign ν hν => T.prefix_support sign ν hν
  formula := fun sign α hm => by
    classical
    by_cases h : α = rootLabel p π
    · obtain ⟨f, hf⟩ := hform sign
      exact ⟨f, localPacketFormula_of_eq
        (congrAtlas_raw_eq (T := T) (hp := hp) (hg := hg) (hind := hind) h) hf⟩
    · obtain ⟨f, hf⟩ := T.formula sign α hm
      exact ⟨f, localPacketFormula_of_eq
        (congrAtlas_raw_ne (T := T) (hp := hp) (hg := hg) (hind := hind) h) hf⟩
  demand := T.demand
  demand_refines := T.demand_refines
  demand_guarded := T.demand_guarded
  demand_loose := T.demand_loose
  demand_raiseSideWeight := T.demand_raiseSideWeight
  demand_transitions := T.demand_transitions
  demand_growthExtension := T.demand_growthExtension
  demand_mono := T.demand_mono
  demand_itemFits := T.demand_itemFits
  demand_floor := T.demand_floor
  evaluate := fun R hR W hW Tt E => congrEval T hp hg hind R hR W hW Tt E
  evaluate_weaken := fun R hR W W' hW hW' h hB Tt E =>
    congrEval_weaken T hp hg hind R hR W W' hW hW' h hB Tt E
  demand_sameShape := T.demand_sameShape
  growth_sameShape := T.growth_sameShape
  growth := T.growth
  growth_raiseSideWeight := T.growth_raiseSideWeight
  growthOfBase := fun R hR W hW ι A E L hL K hLR hK => by
    obtain ⟨H, hH, hgth, hsg⟩ := T.growthOfBase R hR W hW ι A E L hL K hLR hK
    refine ⟨H, hH, ?_, ?_⟩
    · intro i sign j α word hw z hz
      rw [congrEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind) (hR := hR) (hW := hW)
        (Tt := A.test i) (E := E i) (sign := sign) (α := ⟨j.castSucc, α⟩) word z]
      exact hgth i sign j α word hw z hz
    · intro i sign j α word hw z hz hr
      rw [congrEval_jet (T := T) (hp := hp) (hg := hg) (hind := hind) (hR := hR) (hW := hW)
        (Tt := A.test i) (E := E i) (sign := sign) (α := ⟨j.castSucc, α⟩) word z]
      exact hsg i sign j α word hw z hz hr
  sideNeed := T.sideNeed
  sideNeed_raiseSideWeight := T.sideNeed_raiseSideWeight
  bounds := fun R hR hG W hW ι A E B K hK hside =>
    ⟨congrBounds T hp hg hind hR hW A E B
      (Classical.choice (T.bounds R hR hG W hW ι A E B K hK hside))⟩

/-- The literal tail of a germ-equivalent root, retaining the original tree,
request, growth and side budget. Source: 04-calculus.tex:101–127,356–402. -/
def congrTailCoreOf {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f) :
    PacketTailCore C D p π g' :=
  congrTail T hp hg hind hform

/-- The literal congruent tail keeps the same tree and both derivative orders.
Source: 04-calculus.tex:101–127,356–402. -/
theorem congrTailCoreOf_spec {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f) :
    (congrTailCoreOf T hp hg hind hform).atlas.tree = T.atlas.tree ∧
      (T.KeepsOrders → (congrTailCoreOf T hp hg hind hform).KeepsOrders) :=
  ⟨rfl, fun h => h⟩

/-- Transport the given full bounds to that literal congruent tail, retaining
its original source lists and all numerical metadata.
Source: 04-calculus.tex:101–127,356–402,403–489. -/
def congrTailBoundsFromInput {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f)
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} (hW : (T.demand R hR).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
      (fun a => T.evaluate R hR W hW (A.test a) (E a))) :
    TailBoundsOn (tailRequested p π R) (congrTailCoreOf T hp hg hind hform).atlas A E B
      (fun a => (congrTailCoreOf T hp hg hind hform).evaluate R hR W hW (A.test a) (E a)) :=
  congrBounds T hp hg hind hR hW A E B TB

/- Proof sketch. Keep `T.atlas.tree` and replace the raw at the two root labels
`⟨p.castSucc, π⟩` by `g' sign` (`p > 0`, so this is not the packet root and not a leaf).
Atlas fields: `raw_independent` from `hind` there; `absent_raw` there because the old raw
vanished on its domains and every point of a `g'` domain carries a germ-equal old
representative (`hg.1`); the other fields are unchanged. `formula` from `hform` at the root.
Demand, growth and side need are those of `T`. Evaluations: at the root labels transport
each `LiftedEvaluation` along `hg` (same lifts, same jets, since jets are germ-local);
growth, label bounds, sources (`liftedDefect` is germ-local) and transitions (shrink the
open set `W` of `local_remainder` to where the parent germs agree) follow from those of `T`. -/
/-- A tail of `g` gives a tail of every germ-equivalent `g'` with the same tree.
Source: 04-calculus.tex:101–127,356–402. -/
theorem tailCongr_exists {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : PacketFormula C, LocalPacketFormula C (g' sign) f) :
    ∃ T' : PacketTailCore C D p π g', T'.atlas.tree = T.atlas.tree ∧
      (T.KeepsOrders → T'.KeepsOrders) := by
  exact ⟨congrTail T hp hg hind hform, rfl, fun h => h⟩

end Hilbert16.OwningSymbols
