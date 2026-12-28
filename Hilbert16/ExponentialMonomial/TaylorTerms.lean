import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-!
# Taylor terms of an exponential monomial at successive bands

At band `d` a raw coefficient of the monomial `exp (-∑ γ_l Z_l)` is a finite
sum of terms
`c · ∏ (background-atlas raws at depth d) · exp (∑ p_l b_{l,d}) · exp (-∑_{l ≥ d} μ_l Z_{l,d})`.
Crossing band `d` extracts `W_d = exp (-Z_{d,d})`: later rates are translated by
the exact rate-difference formula
`Z_{l,d} - Z_{l,d+1} = Z_{l,d+1} (exp (∑_{q>l} a_{lq} (Z_{q,d} - Z_{q,d+1}) + b_{l,d} - b_{l,d+1}) - 1)`,
dependent powers reduce to later shifts `Z_l = exp (b_l) · exp (∑_{q>l} a_{lq} Z_q)`,
background factors are expanded by their atlas children, and the coefficient of
each power of `W_d` is a finite sum of next-band terms. This file is the finite
formal bookkeeping only.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m : ℕ}

/-- One term at depth `d`: a complex coefficient, background-atlas raw factors
`(atlas, prefix)` at depth `d`, powers of the current background exponentials,
and the exponent vector of the current tail monomial. -/
structure TaylorTerm (m d : ℕ) where
  coeff : ℂ
  factors : List (Fin m × Space d)
  background : Fin m → ℕ
  rate : Space m

namespace TaylorTerm

variable {d : ℕ}

/-- The term `1`. -/
def one : TaylorTerm m d := ⟨1, [], 0, 0⟩

/-- The pure tail monomial `exp (-∑ μ_l Z_l)`. -/
def monomial (μ : Space m) : TaylorTerm m d := ⟨1, [], 0, μ⟩

/-- The single background-atlas raw factor of atlas `l` at prefix `α`. -/
def factor (l : Fin m) (α : Space d) : TaylorTerm m d := ⟨1, [(l, α)], 0, 0⟩

/-- Product of terms. -/
def mul (τ σ : TaylorTerm m d) : TaylorTerm m d :=
  ⟨τ.coeff * σ.coeff, τ.factors ++ σ.factors, τ.background + σ.background, τ.rate + σ.rate⟩

/-- Scalar multiple. -/
def smul (c : ℂ) (τ : TaylorTerm m d) : TaylorTerm m d :=
  ⟨c * τ.coeff, τ.factors, τ.background, τ.rate⟩

end TaylorTerm

/-- A finite formal sum of powers `W^e` with term coefficients, as a list of
pairs `(e, term)`. -/
abbrev TaylorSeries (m d : ℕ) := List (ℝ × TaylorTerm m d)

namespace TaylorSeries

variable {d : ℕ}

/-- The series `1`. -/
def one : TaylorSeries m d := [(0, TaylorTerm.one)]

/-- A single monomial `W^e · τ`. -/
def single (e : ℝ) (τ : TaylorTerm m d) : TaylorSeries m d := [(e, τ)]

/-- Formal product, all pairs. -/
def mul (x y : TaylorSeries m d) : TaylorSeries m d :=
  x.flatMap fun p => y.map fun q => (p.1 + q.1, p.2.mul q.2)

/-- Scalar multiple. -/
def smul (c : ℂ) (x : TaylorSeries m d) : TaylorSeries m d :=
  x.map fun p => (p.1, p.2.smul c)

/-- Keep the exponents below a cutoff. -/
def truncate (M : ℝ) (x : TaylorSeries m d) : TaylorSeries m d :=
  x.filter fun p => decide (p.1 < M)

/-- Truncated product. -/
def mulTrunc (M : ℝ) (x y : TaylorSeries m d) : TaylorSeries m d :=
  truncate M (mul x y)

/-- Truncated `n`-th power. -/
def powTrunc (M : ℝ) (x : TaylorSeries m d) : ℕ → TaylorSeries m d
  | 0 => one
  | n + 1 => mulTrunc M (powTrunc M x n) x

/-- The least exponent occurring, or `1` for the empty series. -/
def minExponent (x : TaylorSeries m d) : ℝ :=
  (x.map Prod.fst).foldr min 1

/-- Enough Taylor degrees to reach the cutoff when every exponent is positive. -/
def taylorDegree (M : ℝ) (x : TaylorSeries m d) : ℕ :=
  Nat.ceil (M / minExponent x) + 1

/-- Truncated `exp x - 1` for a series of strictly positive exponents. -/
def expSubOne (M : ℝ) (x : TaylorSeries m d) : TaylorSeries m d :=
  (List.range (taylorDegree M x)).flatMap fun n =>
    smul ((Nat.factorial (n + 1) : ℂ)⁻¹) (powTrunc M x (n + 1))

/-- Truncated `exp x`. -/
def expTrunc (M : ℝ) (x : TaylorSeries m d) : TaylorSeries m d :=
  one ++ expSubOne M x

/-- Shift every exponent. -/
def shift (e : ℝ) (x : TaylorSeries m d) : TaylorSeries m d :=
  x.map fun p => (p.1 + e, p.2)

/-- The terms at one exponent. -/
def coeffAt (c : ℝ) (x : TaylorSeries m d) : List (TaylorTerm m d) :=
  (x.filter fun p => decide (p.1 = c)).map Prod.snd

end TaylorSeries

/-- Finite children of the background atlases below one cutoff: `kids l α`
lists the atlas-`l` children at the depth-`d` prefix `α`. -/
structure BandChildren (m d : ℕ) where
  kids : Fin m → Space d → Finset ℝ

namespace BandExpansion

variable {k : ℕ} (F : FlagSignature m k) {d : ℕ}

/-- Restrict a rate vector to the later coordinates `l > d` (entries at `l ≤ d`
are discarded after `W_d` is extracted). -/
def laterRate (d : ℕ) (μ : Space m) : Space m := fun l => if d < l.val then μ l else 0

/-- Transport a term to depth `d + 1` with no factors, keeping coefficient,
background powers and later rates. -/
def baseTerm (τ : TaylorTerm m d) : TaylorTerm m (d + 1) :=
  ⟨τ.coeff, [], τ.background, laterRate d τ.rate⟩

/-- The atlas-`l` raw at prefix `α`, expanded in its children below `M`. -/
def factorSeries (K : BandChildren m d) (l : Fin m) (α : Space d) :
    TaylorSeries m (d + 1) :=
  (K.kids l α).toList.map fun c => (c, TaylorTerm.factor l (Fin.snoc α c))

/-- The positive part `b_{l,d} - b_{l,d+1} = ∑_{a > 0} W^a β_{l,a}`. -/
def backgroundIncrement (K : BandChildren m d) (l : Fin m) : TaylorSeries m (d + 1) :=
  ((K.kids l 0).toList.filter fun a => decide (0 < a)).map
    fun a => (a, TaylorTerm.factor l (Fin.snoc (0 : Space d) a))

/-- The next-band dependent scale `Z_{l,d+1} = exp (b_l) · exp (∑_{q>l} a_{lq} Z_q)`. -/
def dependentScale (l : Fin m) : TaylorTerm m (d + 1) :=
  ⟨1, [], Pi.single l 1, fun q => -F.coefficient l q⟩

/-- The rate differences `δ_l = Z_{l,d} - Z_{l,d+1}`, by descending induction:
zero at free nodes, and at a dependent node
`Z_{l,d+1} (exp (∑_{q>l} a_{lq} δ_q + b_{l,d} - b_{l,d+1}) - 1)`. -/
def rateDifference (K : BandChildren m d) (M : ℝ) (l : Fin m) : TaylorSeries m (d + 1) :=
  if l ∈ Set.range F.freeNode then []
  else
    TaylorSeries.mulTrunc M [(0, dependentScale F l)]
      (TaylorSeries.expSubOne M
        ((List.finRange m).attach.flatMap (fun q =>
          if _h : l < q.1 then
            TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference K M q.1)
          else []) ++
          backgroundIncrement K l))
termination_by m - l.val
decreasing_by omega

/-- The factor `exp (p_l (b_{l,d} - b_{l,d+1}))` of one background power, and `1` when
the power vanishes. -/
def backgroundFactor (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d) (l : Fin m) :
    TaylorSeries m (d + 1) :=
  if τ.background l = 0 then TaylorSeries.one
  else TaylorSeries.expTrunc M (TaylorSeries.smul (τ.background l : ℂ) (backgroundIncrement K l))

/-- The full band-`d` expansion of one term, as a series in `W_d` whose
exponents include the extracted `W_d^{μ_d}`, exact below the cutoff `M`.
Background-atlas factors may have negative children at nonzero prefixes, so
the positive series are truncated only after allowing for their least
exponent. -/
def expandTerm (K : BandChildren m d) (hd : d < m) (M : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries m (d + 1) :=
  let e := τ.rate ⟨d, hd⟩
  let factors := τ.factors.foldr
    (fun f acc => TaylorSeries.mul (factorSeries K f.1 f.2) acc) TaylorSeries.one
  let M' := M - e - min 0 (TaylorSeries.minExponent factors)
  let backgrounds := (List.finRange m).foldr
    (fun l acc => TaylorSeries.mulTrunc M' (backgroundFactor K M' τ l) acc)
    TaylorSeries.one
  let rates := TaylorSeries.expTrunc M'
    ((List.finRange m).flatMap fun l =>
      if d < l.val then
        TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M' l)
      else [])
  TaylorSeries.truncate M (TaylorSeries.shift e
    (TaylorSeries.mul [(0, baseTerm τ)]
      (TaylorSeries.mul factors (TaylorSeries.mulTrunc M' backgrounds rates))))

/-- The cutoff used for the child exponent `c`: an integer step above `c`. -/
def childCutoff (c : ℝ) : ℝ := (⌈c⌉ : ℝ) + 1

theorem lt_childCutoff (c : ℝ) : c < childCutoff c := by
  unfold childCutoff
  linarith [Int.le_ceil c]

/-- The next-band terms at the child exponent `c`, computed with the cutoff
`childCutoff c`. The background-atlas children of a term are kept up to
`childCutoff c + kidShift τ`: a child of one factor above `childCutoff c` still
lands below it after a negative current rate or negative children of the
other factors, so `kidShift τ` is at least minus the least exponent the rest
of the term can contribute (04-calculus.tex:292–303, "choose the finite
truncations deep enough"). -/
def childTerms (K : ℝ → BandChildren m d) (kidShift : TaylorTerm m d → ℝ) (hd : d < m) (c : ℝ)
    (terms : List (TaylorTerm m d)) : List (TaylorTerm m (d + 1)) :=
  terms.flatMap fun τ =>
    TaylorSeries.coeffAt c (expandTerm F (K (childCutoff c + kidShift τ)) hd (childCutoff c) τ)

end BandExpansion

/-- Background-atlas children of a packet core, below a cutoff, for one sign. -/
def coreChildren {Tag : Type} {k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (sign : Bool) (d : ℕ) (hd : d < m) (M : ℝ) :
    BandChildren m d where
  kids l α := ((C.backgroundAtlas l).tree.children_left_finite sign ⟨d, hd⟩ α M).toFinset.filter
    fun a => decide (a < M)

/-- A lower bound, at most `0`, of all children of a background atlas at one prefix. -/
def atlasChildLower {Tag : Type} {k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (sign : Bool) (d : ℕ) (hd : d < m)
    (l : Fin m) (α : Space d) : ℝ :=
  ((C.backgroundAtlas l).tree.children_left_finite sign ⟨d, hd⟩ α 0).toFinset.fold min 0 id

/-- The cutoff-independent lower bound of the expansion exponents of one term. -/
def termLower {Tag : Type} {k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (sign : Bool) (d : ℕ) (hd : d < m)
    (τ : TaylorTerm m d) : ℝ :=
  (τ.factors.map fun f => atlasChildLower C sign d hd f.1 f.2).sum + τ.rate ⟨d, hd⟩

/-- How far beyond the child cutoff the background-atlas children of a term
are kept: minus its exponent lower bound when that is negative. -/
def coreKidShift {Tag : Type} {k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (sign : Bool) (d : ℕ) (hd : d < m) (τ : TaylorTerm m d) : ℝ :=
  -min 0 (termLower C sign d hd τ)

/-- The terms of the monomial `exp (-∑ γ_l Z_l)` at a label, by successive
band expansions from the single root term.
Source: 04-calculus.tex:337–346. -/
def labelTerms {Tag : Type} {k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) :
    (d : ℕ) → d ≤ m → Space d → List (TaylorTerm m d)
  | 0, _, _ => [TaylorTerm.monomial γ]
  | d + 1, hd, α =>
      BandExpansion.childTerms F (fun M => coreChildren C sign d hd M) (coreKidShift C sign d hd) hd
        (α (Fin.last d)) (labelTerms C γ sign d (Nat.le_of_succ_le hd) (Fin.init α))

end Hilbert16.ExponentialMonomial
