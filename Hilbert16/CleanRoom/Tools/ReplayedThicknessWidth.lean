import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ExactWidthTransport
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedOrdinaryStores
import Hilbert16.CleanRoom.Tools.ReplayedRegularBack
import Hilbert16.CleanRoom.Tools.UnchangedSuffixInputs
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The exact width on the replayed stored thickness prefix

On a chart which continues an admitted chart by stores of its ordinary
inputs, a normalized axis, the center block, two selections and a
correction, the stored slots read the ordinary inputs of the admitted
chart, and the center block has a differentiable left inverse of its
inputs on the whole real domain. Every regular width of the admitted chart
is therefore read exactly on the continued chart.
Source: `05-elimination.tex:247–269,302–318,710–748,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A store of an ordinary input keeps the inputs. -/
theorem Instruction.StoresInput.keepsInputs {i : Instruction} {a : ℕ} (h : i.StoresInput a) :
    i.keepsInputs := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h.absorb
  trivial

/-- A passive replay shifts the numbers of the stored ordinary inputs at
the front by the size of its passive block. -/
theorem Retention.Trace.front_stores {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.Trace r is js) (hp : p.Passive)
    (noRestrict : ∀ s l : ℕ, is[s]? ≠ some (Instruction.restrict l)) {o s : ℕ}
    (stores : ∀ t < s, ∃ i, is[t]? = some i ∧ i.StoresInput (o + t)) :
    ∀ t < s, ∃ j, js[t]? = some j ∧ j.StoresInput ((D.n - E.n) + o + t) := by
  intro t ht
  obtain ⟨i,hi,st⟩ := stores t ht
  obtain ⟨j,hj,sj⟩ := (h.front_steps hp t (fun s _ l => noRestrict s l)).2 (o + t) i hi st
  exact ⟨j,hj,by rwa [Nat.add_assoc]⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regular width of an admitted chart is read exactly on its
continuation by stores of its ordinary inputs, a normalized axis, the
center block and operations which keep the inputs. -/
theorem Segment.replayed_thickness_width_of_tail (calculus : Packages.FormulaPacketClosure source)
    {X J K X₂ V W₂ : Endpoint source} (G : Segment X J K) (pass : G.retention.Passive)
    (dim : J.n = K.n) (keep : ∀ a < J.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a))
    (kept : J.AnchorsKept K G.earlier)
    (stores : ∀ t < X.n, ∃ ins, K.instructions[J.path.length + t]? = some ins ∧
      ins.StoresInput ((J.n - X.n) + t))
    (S' : List Instruction) (allS : ∀ i ∈ S', i.keepsInputs)
    (h₁ : J.Earlier X₂) (h₂ : X₂.Earlier V) (h₃ : V.Earlier W₂) (h₄ : W₂.Earlier K)
    (iS : X₂.instructions = J.instructions ++ S') (f' : X₂.Expression) (c' : Space X₂.n)
    (L' : Space X₂.n ≃L[ℝ] Space X₂.n)
    (iA : V.instructions = X₂.instructions ++ [.absorb f',.affine X₂.b c' L'])
    {e l a' : ℕ} {z' : Fin V.n} (b' : Space a') (u : Space 1) (hV : V.n = a'+1)
    (hz' : z'.val+1 = V.n) (nV : V.n = X₂.n)
    (iC : W₂.instructions = V.instructions ++
      [.absorb ((PacketFormula.base (Fin.last V.d) :
        PacketFormula (V.d+1) V.n V.m V.k).centerSum z' e l (e-1))] ++
      Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a'))^[e-1]
        (.base (Fin.last V.d).castSucc : PacketFormula (V.d+2) (a'+1) V.m V.k)))
    (tail : List Instruction) (iT : K.instructions = W₂.instructions ++ tail)
    (allT : ∀ i ∈ tail, i.keepsInputs)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J) :
    ∃ v : StageWidth K, HEq v.exponent w.exponent ∧ v.Regular K ∧ v.moderateUnit K ∧
      EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain := by
  -- the stored slots read the ordinary inputs of the admitted chart
  have front : ∀ i : Fin X.n, ∃ t,
      (∀ s < t, ∀ ins, K.instructions[J.path.length + s]? = some ins → ins.keepsInputs) ∧
      ∃ ins, K.instructions[J.path.length + t]? = some ins ∧ ins.StoresInput ((J.n - X.n) + i.val) := by
    intro i
    refine ⟨i.val,fun s hs ins hins => ?_,stores i.val i.isLt⟩
    obtain ⟨ins',h',st⟩ := stores s (by omega)
    rw [hins] at h'
    obtain rfl := Option.some.inj h'
    exact st.keepsInputs
  obtain ⟨ord,form,read⟩ := G.ordinary_formulas_of_front_stores pass dim keep front
  -- the back map of the center block on the stored chart
  have sameT : W₂.SameInputs K := h₄.sameInputs_of_unchanged tail iT allT
  have sameS : J.SameInputs X₂ := h₁.sameInputs_of_unchanged S' iS allS
  obtain ⟨hJX,dimS,readS⟩ := sameS
  obtain ⟨hkS,_⟩ := Endpoint.inputAt_free h₁
  obtain ⟨hkT,_⟩ := Endpoint.inputAt_free h₄
  obtain ⟨hkG,_⟩ := Endpoint.inputAt_free G.earlier
  have dimT : W₂.n + W₂.k = K.n + K.k := by obtain ⟨_,d,_⟩ := sameT; exact d
  have dimW : W₂.n = a'+1 := by omega
  obtain ⟨h,back,inverse,smooth,C,hC,bound⟩ :=
    InductionCases.stored_full_back h₂ nV f' c' L' iA hz' b' u hV dimW h₃ sameT iC
  -- read the back map on the inputs of the admitted chart
  let recast : Space (J.n+J.k) →L[ℝ] Space (X₂.n+X₂.k) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (J.n+J.k) => ℝ)
      (Fin.cast dimS.symm j)
  have recastNorm : ‖recast‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun j => ?_
    exact norm_le_pi_norm y _
  have atStart : ∀ x, recast (G.atStart x) = X₂.inputAt K h x := by
    intro x
    have e : G.atStart = J.inputAt X₂ hJX ∘ X₂.inputAt K h := Endpoint.inputAt_trans hJX h
    funext j
    change G.atStart x (Fin.cast dimS.symm j) = _
    rw [e,Function.comp_apply,readS]
    simp
  have diff' : ∀ y, DifferentiableAt ℝ back (recast y) → DifferentiableAt ℝ (back ∘ recast) y :=
    fun y hy => hy.comp y recast.differentiableAt
  have deriv' : ∀ y, DifferentiableAt ℝ back (recast y) →
      ‖fderiv ℝ (back ∘ recast) y‖ ≤ ‖fderiv ℝ back (recast y)‖ := by
    intro y hy
    have chain : fderiv ℝ (back ∘ recast) y = (fderiv ℝ back (recast y)).comp recast := by
      rw [fderiv_comp y hy recast.differentiableAt,recast.fderiv]
    rw [chain]
    calc ‖(fderiv ℝ back (recast y)).comp recast‖ ≤ ‖fderiv ℝ back (recast y)‖ * ‖recast‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ back (recast y)‖ * 1 := mul_le_mul_of_nonneg_left recastNorm (norm_nonneg _)
      _ = _ := mul_one _
  have inverse' : ∀ x ∈ K.field.core.realDomain, (back ∘ recast) (G.atStart x) = x := by
    intro x hx
    change back (recast (G.atStart x)) = x
    rw [atStart]
    exact inverse x hx
  have smooth' : ∀ x ∈ K.field.core.realDomain, DifferentiableAt ℝ (back ∘ recast) (G.atStart x) := by
    intro x hx
    apply diff'
    rw [atStart]
    exact smooth x hx
  have bound' : ∀ᶠ a in atTop, DifferentiableAt ℝ (back ∘ recast) (G.atStart (K.anchors.point a)) ∧
      ‖fderiv ℝ (back ∘ recast) (G.atStart (K.anchors.point a))‖ ≤ C := by
    filter_upwards [bound] with a ha
    have hd : DifferentiableAt ℝ back (recast (G.atStart (K.anchors.point a))) := by
      rw [atStart]
      exact ha.1
    refine ⟨diff' _ hd,(deriv' _ hd).trans ?_⟩
    rw [atStart]
    exact ha.2
  have dimJK : J.n+J.k = K.n+K.k := by omega
  exact G.transport_width_exact calculus w reg paid ord form read dimJK (back ∘ recast) inverse' kept C bound' smooth'

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regular width of an admitted chart is read exactly on its
continuation by stores of its ordinary inputs, a normalized axis, the
center block, two selections and a correction. -/
theorem Segment.replayed_thickness_width (calculus : Packages.FormulaPacketClosure source)
    {X J K X₂ V W₂ : Endpoint source} (G : Segment X J K) (pass : G.retention.Passive)
    (dim : J.n = K.n) (keep : ∀ a < J.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a))
    (kept : J.AnchorsKept K G.earlier)
    (stores : ∀ t < X.n, ∃ ins, K.instructions[J.path.length + t]? = some ins ∧
      ins.StoresInput ((J.n - X.n) + t))
    (S' : List Instruction) (allS : ∀ i ∈ S', i.keepsInputs)
    (h₁ : J.Earlier X₂) (h₂ : X₂.Earlier V) (h₃ : V.Earlier W₂) (h₄ : W₂.Earlier K)
    (iS : X₂.instructions = J.instructions ++ S') (f' : X₂.Expression) (c' : Space X₂.n)
    (L' : Space X₂.n ≃L[ℝ] Space X₂.n)
    (iA : V.instructions = X₂.instructions ++ [.absorb f',.affine X₂.b c' L'])
    {e l a' : ℕ} {z' : Fin V.n} (b' : Space a') (u : Space 1) (hV : V.n = a'+1)
    (hz' : z'.val+1 = V.n) (nV : V.n = X₂.n)
    (iC : W₂.instructions = V.instructions ++
      [.absorb ((PacketFormula.base (Fin.last V.d) :
        PacketFormula (V.d+1) V.n V.m V.k).centerSum z' e l (e-1))] ++
      Replacement.regular b' u 0 ((PacketFormula.deriv (Fin.last a'))^[e-1]
        (.base (Fin.last V.d).castSucc : PacketFormula (V.d+2) (a'+1) V.m V.k)))
    (iT : K.instructions = W₂.instructions ++ [.select,.select,.adjust])
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J) :
    ∃ v : StageWidth K, HEq v.exponent w.exponent ∧ v.Regular K ∧ v.moderateUnit K ∧
      EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain :=
  G.replayed_thickness_width_of_tail calculus pass dim keep kept stores S' allS h₁ h₂ h₃ h₄ iS f' c' L' iA
    b' u hV hz' nV iC [.select,.select,.adjust] iT
    (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl | rfl <;> trivial)
      w reg paid

#print axioms Instruction.StoresInput.keepsInputs
#print axioms Retention.Trace.front_stores
#print axioms Segment.replayed_thickness_width_of_tail
#print axioms Segment.replayed_thickness_width

end Hilbert16.CleanRoom
