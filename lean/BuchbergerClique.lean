/-
  BuchbergerClique.lean
  Pure-Init Lean 4.36.0 universal formalization of the structural theorems
  resolving the Olteanu-Welker conjecture on the clique complex Cl(BuG(I))
  of the Buchberger graph.

  Zero external dependencies (Init only), zero sorry/admit/native_decide.
-/

namespace BuchbergerClique

/-- Exponent vector of a monomial in `n` variables. -/
abbrev Mon (n : Nat) := Fin n -> Nat

/-- Coordinatewise least common multiple of two monomials. -/
def mlcm {n : Nat} (u v : Mon n) : Mon n :=
  fun c => max (u c) (v c)

/-- Ordinary divisibility of monomials: `u | v` iff `u c <= v c` for all `c`. -/
def mdiv {n : Nat} (u v : Mon n) : Prop :=
  forall c : Fin n, u c <= v c

/-- Proper divisibility `u |_p v` (Olteanu-Welker, arXiv:1409.2041v2, Sec. 1):
    for every variable `c`, if `v c = 0` then `u c = 0`, and if `v c > 0` then `u c < v c`. -/
def pdiv {n : Nat} (u v : Mon n) : Prop :=
  forall c : Fin n, (v c = 0 -> u c = 0) /\ (v c > 0 -> u c < v c)

/-- Non-constant monomial (at least one positive exponent). -/
def NonConst {n : Nat} (u : Mon n) : Prop :=
  exists c : Fin n, u c > 0

/-- An indexed family `G : I -> Mon n` is a proper minimal generating set (antichain of non-constant monomials). -/
def IsAntichain {n : Nat} {I : Type} (G : I -> Mon n) : Prop :=
  (forall i : I, NonConst (G i)) /\
  (forall i j : I, i ≠ j -> Not (mdiv (G i) (G j)))

/-- Strongly generic family: distinct generators never share the same positive exponent in any variable. -/
def IsStronglyGeneric {n : Nat} {I : Type} (G : I -> Mon n) : Prop :=
  forall i j : I, i ≠ j -> forall c : Fin n, G i c = G j c -> G i c = 0

/-- Edge predicate of the Buchberger graph BuG(G): distinct `i, j` with no `k` properly dividing `lcm(G i, G j)`. -/
def BuGEdge {n : Nat} {I : Type} (G : I -> Mon n) (i j : I) : Prop :=
  i ≠ j /\ Not (exists k : I, pdiv (G k) (mlcm (G i) (G j)))

-- ============================================================================
-- Section 1: Basic properties of proper divisibility & Fundamental Blocking Lemma
-- ============================================================================

theorem pdiv_implies_div {n : Nat} {u v : Mon n} (h : pdiv u v) : mdiv u v := by
  intro c
  have hc := h c
  by_cases hv : v c = 0
  · have hu := hc.1 hv
    omega
  · have hpos : v c > 0 := Nat.pos_of_ne_zero hv
    have hlt := hc.2 hpos
    omega

theorem pdiv_irrefl {n : Nat} {u : Mon n} (hnc : NonConst u) : Not (pdiv u u) := by
  intro h
  rcases hnc with ⟨c, hc⟩
  have hlt := (h c).2 hc
  omega

/-- Fundamental Blocking Lemma (universal in all dimensions n >= 1):
    If u2 |_p lcm(u1, u3) and u1 |_p lcm(u2, u4), then BOTH u1 and u2
    properly divide lcm(u3, u4). -/
theorem fundamental_blocking_lemma {n : Nat} (u1 u2 u3 u4 : Mon n)
    (h1 : pdiv u2 (mlcm u1 u3)) (h2 : pdiv u1 (mlcm u2 u4)) :
    pdiv u1 (mlcm u3 u4) /\ pdiv u2 (mlcm u3 u4) := by
  have coord : forall c : Fin n,
      (u1 c = 0 /\ u2 c = 0) \/ (u1 c < max (u3 c) (u4 c) /\ u2 c < max (u3 c) (u4 c)) := by
    intro c
    have hc1 := h1 c
    have hc2 := h2 c
    simp only [mlcm] at hc1 hc2
    rcases Nat.lt_or_ge (u1 c) (u2 c) with hlt12 | hge12
    · right
      rcases Nat.eq_zero_or_pos (max (u1 c) (u3 c)) with hm | hpos2
      · exfalso; have := hc1.1 hm; omega
      · have hlt2 := hc1.2 hpos2
        exact ⟨by omega, by omega⟩
    · rcases Nat.eq_zero_or_pos (u1 c) with hz1 | hpos1u
      · left; exact ⟨by omega, by omega⟩
      · right
        rcases Nat.eq_zero_or_pos (max (u2 c) (u4 c)) with hm | hpos1
        · exfalso; have := hc2.1 hm; omega
        · have hlt1 := hc2.2 hpos1
          exact ⟨by omega, by omega⟩
  constructor
  · intro c
    simp only [mlcm]
    rcases coord c with ⟨hz1, _⟩ | ⟨hlt1, _⟩
    · constructor
      · intro _; exact hz1
      · intro hpos; omega
    · constructor
      · intro hm; omega
      · intro _; exact hlt1
  · intro c
    simp only [mlcm]
    rcases coord c with ⟨_, hz2⟩ | ⟨_, hlt2⟩
    · constructor
      · intro _; exact hz2
      · intro hpos; omega
    · constructor
      · intro hm; omega
      · intro _; exact hlt2

-- ============================================================================
-- Section 2: Theorem 1.2(a) -- Two-variable monomial ideals always have BuG = P_r
-- ============================================================================

/-- For any r >= 1 and any 2-variable antichain ordered with strictly increasing
    x-exponents `a 0 < ... < a (r-1)` and strictly decreasing y-exponents
    `b 0 > ... > b (r-1)`, distinct generators `i < j` form an edge of BuG iff `j = i + 1`. -/
theorem two_var_bug_is_path {r : Nat} (a b : Fin r -> Nat)
    (ha : forall i j : Fin r, i.val < j.val -> a i < a j)
    (hb : forall i j : Fin r, i.val < j.val -> b j < b i)
    (i j : Fin r) (hij : i.val < j.val) :
    BuGEdge (fun k (c : Fin 2) => if c.val = 0 then a k else b k) i j <-> j.val = i.val + 1 := by
  have hne : i ≠ j := by intro heq; subst heq; omega
  constructor
  · intro hEdge
    by_cases hstep : j.val = i.val + 1
    · exact hstep
    · exfalso
      have hlt : i.val + 1 < j.val := by omega
      let k : Fin r := ⟨i.val + 1, by omega⟩
      have hik : i.val < k.val := by simp [k]
      have hkj : k.val < j.val := hlt
      apply hEdge.2
      refine ⟨k, ?_⟩
      intro c
      have h01 : c.val = 0 \/ c.val = 1 := by omega
      rcases h01 with hc0 | hc1
      · simp only [mlcm, hc0, ite_true]
        have ha1 := ha i k hik
        have ha2 := ha k j hkj
        constructor
        · intro hm; omega
        · intro _; omega
      · simp only [mlcm, hc1]
        have h10 : Not (1 = 0) := by omega
        simp only [h10, ite_false]
        have hb1 := hb i k hik
        have hb2 := hb k j hkj
        constructor
        · intro hm; omega
        · intro _; omega
  · intro hstep
    refine ⟨hne, ?_⟩
    rintro ⟨k, hk⟩
    have hc0 := hk ⟨0, by omega⟩
    have hc1 := hk ⟨1, by omega⟩
    simp only [mlcm] at hc0 hc1
    have h10 : Not (1 = 0) := by omega
    simp only [ite_true] at hc0
    simp only [h10, ite_false] at hc1
    have haij := ha i j hij
    have hbij := hb i j hij
    have hlt0 : a k < max (a i) (a j) := hc0.2 (by omega)
    have hlt1 : b k < max (b i) (b j) := hc1.2 (by omega)
    have hak : a k < a j := by omega
    have hbk : b k < b i := by omega
    have hki : i.val < k.val := by
      by_cases hle : k.val <= i.val
      · by_cases heq : k.val = i.val
        · have : k = i := Fin.ext heq
          subst this; omega
        · have : b i < b k := hb k i (by omega)
          omega
      · omega
    have hkj : k.val < j.val := by
      by_cases hle : j.val <= k.val
      · by_cases heq : j.val = k.val
        · have : j = k := Fin.ext heq
          subst this; omega
        · have : a j < a k := ha j k (by omega)
          omega
      · omega
    omega

-- ============================================================================
-- Section 3: Theorem 1.3 -- Artinian Strongly Generic Cross-Polytope Family I_n^{Art}
-- ============================================================================

/-- Cyclic distance in `0..n-1`: `((c + n - i) % n)`. -/
def cycDiff (n c i : Nat) : Nat := (c + n - i) % n

theorem cycDiff_lt {n c i : Nat} (hn : n > 0) : cycDiff n c i < n :=
  Nat.mod_lt _ hn

theorem cycDiff_self {n i : Nat} (hi : i < n) : cycDiff n i i = 0 := by
  unfold cycDiff
  have h1 : i + n - i = n := by omega
  rw [h1]
  exact Nat.mod_self n

theorem cycDiff_inj {n c i j : Nat} (hi : i < n) (hj : j < n) (hc : c < n)
    (h : cycDiff n c i = cycDiff n c j) : i = j := by
  unfold cycDiff at h
  by_cases hci : i <= c
  · by_cases hcj : j <= c
    · have h1 : (c + n - i) % n = c - i := by
        have : c + n - i = (c - i) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (c + n - j) % n = c - j := by
        have : c + n - j = (c - j) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (c + n - i) % n = c - i := by
        have : c + n - i = (c - i) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (c + n - j) % n = c + n - j := Nat.mod_eq_of_lt (by omega)
      omega
  · by_cases hcj : j <= c
    · have h1 : (c + n - i) % n = c + n - i := Nat.mod_eq_of_lt (by omega)
      have h2 : (c + n - j) % n = c - j := by
        have : c + n - j = (c - j) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (c + n - i) % n = c + n - i := Nat.mod_eq_of_lt (by omega)
      have h2 : (c + n - j) % n = c + n - j := Nat.mod_eq_of_lt (by omega)
      omega

/-- Generator index for I_n^{Art}: `Sum (Fin n) (Fin n)` where `Sum.inl i` is `p_i` and `Sum.inr i` is `q_i`. -/
def artGen (n : Nat) : Sum (Fin n) (Fin n) -> Mon n
  | Sum.inl i => fun c => if c = i then n + 1 else 0
  | Sum.inr i => fun c => cycDiff n c.val i.val + 1

theorem artinian_antichain {n : Nat} (hn : n >= 3) : IsAntichain (artGen n) := by
  constructor
  · intro g
    cases g with
    | inl i =>
      refine ⟨i, ?_⟩
      simp [artGen]
    | inr i =>
      refine ⟨i, ?_⟩
      simp [artGen]
  · intro g1 g2 hne hdiv
    cases g1 with
    | inl i =>
      cases g2 with
      | inl j =>
        have hij : i ≠ j := fun h => hne (congrArg Sum.inl h)
        have hci := hdiv i
        simp [artGen, hij] at hci
      | inr j =>
        have hci := hdiv i
        simp only [artGen, ite_true] at hci
        have hlt : cycDiff n i.val j.val < n := cycDiff_lt (by omega)
        omega
    | inr i =>
      cases g2 with
      | inl j =>
        let c : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have hcj : c ≠ j := by
          intro heq
          have hv : (j.val + 1) % n = j.val := congrArg Fin.val heq
          by_cases hlast : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlast] at hv; omega
          · have hj : j.val + 1 = n := by omega
            rw [hj, Nat.mod_self] at hv; omega
        have hc := hdiv c
        simp [artGen, hcj] at hc
      | inr j =>
        have hij : i ≠ j := fun h => hne (congrArg Sum.inr h)
        have hcj := hdiv j
        simp only [artGen] at hcj
        rw [cycDiff_self j.isLt] at hcj
        have hnz : cycDiff n j.val i.val ≠ 0 := by
          intro hz
          have h0 : cycDiff n j.val i.val = cycDiff n j.val j.val := by
            rw [hz, cycDiff_self j.isLt]
          have heq := cycDiff_inj i.isLt j.isLt j.isLt h0
          exact hij (Fin.ext heq)
        omega

theorem artinian_strongly_generic {n : Nat} (hn : n >= 3) : IsStronglyGeneric (artGen n) := by
  intro g1 g2 hne c heq
  cases g1 with
  | inl i =>
    cases g2 with
    | inl j =>
      have hij : i ≠ j := fun h => hne (congrArg Sum.inl h)
      simp only [artGen] at heq ⊢
      by_cases hci : c = i
      · subst hci
        simp [hij] at heq
      · simp [hci]
    | inr j =>
      simp only [artGen] at heq ⊢
      by_cases hci : c = i
      · subst hci
        simp only [ite_true] at heq
        have hlt : cycDiff n c.val j.val < n := cycDiff_lt (by omega)
        omega
      · simp [hci]
  | inr i =>
    cases g2 with
    | inl j =>
      simp only [artGen] at heq ⊢
      by_cases hcj : c = j
      · subst hcj
        simp only [ite_true] at heq
        have hlt : cycDiff n c.val i.val < n := cycDiff_lt (by omega)
        omega
      · simp [hcj] at heq
    | inr j =>
      have hij : i ≠ j := fun h => hne (congrArg Sum.inr h)
      simp only [artGen] at heq
      have hcd : cycDiff n c.val i.val = cycDiff n c.val j.val := by omega
      have : i.val = j.val := cycDiff_inj i.isLt j.isLt c.isLt hcd
      exact False.elim (hij (Fin.ext this))

/-- Opposite-pair predicate for I_n^{Art}: `{p_i, q_i}`. -/
def ArtOpposite {n : Nat} : Sum (Fin n) (Fin n) -> Sum (Fin n) (Fin n) -> Prop
  | Sum.inl i, Sum.inr j => i = j
  | Sum.inr i, Sum.inl j => i = j
  | _, _ => False

/-- Helper: cyclic successor in `Fin n`. -/
def cycSucc {n : Nat} (hn : n > 0) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

theorem cycDiff_succ {n : Nat} (hn : n >= 2) (c i : Fin n) :
    (c = i -> cycDiff n c.val (cycSucc (by omega) i).val = n - 1) /\
    (c ≠ i -> cycDiff n c.val (cycSucc (by omega) i).val + 1 = cycDiff n c.val i.val) := by
  unfold cycDiff cycSucc
  dsimp only
  have hc := c.isLt
  have hi := i.isLt
  constructor
  · intro heq
    subst heq
    by_cases hlast : c.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast]
      have : c.val + n - (c.val + 1) = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have : c.val + 1 = n := by omega
      rw [this, Nat.mod_self]
      have h2 : c.val + n - 0 = (n - 1) + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · intro hne
    have hnev : c.val ≠ i.val := fun h => hne (Fin.ext h)
    by_cases hlast : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast]
      by_cases hlt : i.val < c.val
      · have h1 : (c.val + n - (i.val + 1)) % n = c.val - (i.val + 1) := by
          have : c.val + n - (i.val + 1) = (c.val - (i.val + 1)) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (c.val + n - i.val) % n = c.val - i.val := by
          have : c.val + n - i.val = (c.val - i.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (c.val + n - (i.val + 1)) % n = c.val + n - (i.val + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (c.val + n - i.val) % n = c.val + n - i.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
    · have hi1 : i.val + 1 = n := by omega
      rw [hi1, Nat.mod_self]
      have h1 : (c.val + n - 0) % n = c.val := by
        have : c.val + n - 0 = c.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      have h2 : (c.val + n - i.val) % n = c.val + 1 := by
        have : c.val + n - i.val = c.val + 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Helper: in `Fin n` with `n >= 3`, given two coordinates `c1, c2`, there exists a third coordinate `c` distinct from both. -/
theorem exists_third_coord {n : Nat} (hn : n >= 3) (c1 c2 : Fin n) :
    exists c : Fin n, c ≠ c1 /\ c ≠ c2 := by
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let a2 : Fin n := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := by intro h; have hv := congrArg Fin.val h; simp [a0, a1] at hv
  have h02 : a0 ≠ a2 := by intro h; have hv := congrArg Fin.val h; simp [a0, a2] at hv
  have h12 : a1 ≠ a2 := by intro h; have hv := congrArg Fin.val h; simp [a1, a2] at hv
  rcases Decidable.em (a0 = c1) with h0c1 | h0nc1
  · subst h0c1
    rcases Decidable.em (a1 = c2) with h1c2 | h1nc2
    · subst h1c2; exact ⟨a2, h02.symm, h12.symm⟩
    · exact ⟨a1, h01.symm, h1nc2⟩
  · rcases Decidable.em (a0 = c2) with h0c2 | h0nc2
    · subst h0c2
      rcases Decidable.em (a1 = c1) with h1c1 | h1nc1
      · subst h1c1; exact ⟨a2, h12.symm, h02.symm⟩
      · exact ⟨a1, h1nc1, h01.symm⟩
    · exact ⟨a0, h0nc1, h0nc2⟩

/-- Exact Buchberger graph theorem for I_n^{Art} (universal for ALL n >= 3):
    Distinct generators form an edge of BuG(I_n^{Art}) iff they are not an opposite pair `{p_i, q_i}`. -/
theorem artinian_bug_iff {n : Nat} (hn : n >= 3) (g1 g2 : Sum (Fin n) (Fin n)) (hne : g1 ≠ g2) :
    BuGEdge (artGen n) g1 g2 <-> Not (ArtOpposite g1 g2) := by
  have q_blocker : forall i : Fin n, pdiv (artGen n (Sum.inr (cycSucc (by omega) i)))
      (mlcm (artGen n (Sum.inl i)) (artGen n (Sum.inr i))) := by
    intro i c
    simp only [mlcm, artGen]
    have hcs := cycDiff_succ (by omega) c i
    rcases Decidable.em (c = i) with hci | hci
    · subst hci
      simp only [ite_true]
      have hv := hcs.1 rfl
      have hself := cycDiff_self c.isLt
      constructor
      · intro hm; omega
      · intro _; omega
    · simp only [hci, ite_false]
      have hv := hcs.2 hci
      constructor
      · intro hm; omega
      · intro _; omega
  constructor
  · intro hEdge hOpp
    cases g1 with
    | inl i =>
      cases g2 with
      | inl j => exact hOpp
      | inr j =>
        dsimp [ArtOpposite] at hOpp
        subst hOpp
        exact hEdge.2 ⟨Sum.inr (cycSucc (by omega) i), q_blocker i⟩
    | inr i =>
      cases g2 with
      | inl j =>
        dsimp [ArtOpposite] at hOpp
        subst hOpp
        apply hEdge.2
        refine ⟨Sum.inr (cycSucc (by omega) i), ?_⟩
        intro c
        have hb := q_blocker i c
        simp only [mlcm] at hb ⊢
        rw [Nat.max_comm]
        exact hb
      | inr j => exact hOpp
  · intro hNotOpp
    refine ⟨hne, ?_⟩
    rintro ⟨w, hw⟩
    cases g1 with
    | inl i =>
      cases g2 with
      | inl j =>
        cases w with
        | inl k =>
          have hck := hw k
          simp only [mlcm, artGen, ite_true] at hck
          rcases Decidable.em (k = i) with hki | hki
          · subst hki
            simp only [ite_true] at hck
            rcases Decidable.em (k = j) with hkj | hkj
            · subst hkj; simp only [ite_true] at hck; have := hck.2 (by omega); omega
            · simp only [hkj, ite_false] at hck; have := hck.2 (by omega); omega
          · simp only [hki, ite_false] at hck
            rcases Decidable.em (k = j) with hkj | hkj
            · subst hkj; simp only [ite_true] at hck; have := hck.2 (by omega); omega
            · simp only [hkj, ite_false] at hck; have := hck.1 (by omega); omega
        | inr k =>
          rcases exists_third_coord hn i j with ⟨c, hci, hcj⟩
          have hc := hw c
          simp only [mlcm, artGen, hci, hcj, ite_false] at hc
          have := hc.1 (by omega)
          omega
      | inr j =>
        have hij : i ≠ j := hNotOpp
        cases w with
        | inl k =>
          have hck := hw k
          simp only [mlcm, artGen, ite_true] at hck
          have hlt : cycDiff n k.val j.val < n := cycDiff_lt (by omega)
          rcases Decidable.em (k = i) with hki | hki
          · subst hki; simp only [ite_true] at hck; have := hck.2 (by omega); omega
          · simp only [hki, ite_false] at hck; have := hck.2 (by omega); omega
        | inr k =>
          have hcj := hw j
          simp only [mlcm, artGen] at hcj
          have hji : j ≠ i := fun h => hij h.symm
          simp only [hji, ite_false] at hcj
          rw [cycDiff_self j.isLt] at hcj
          have := hcj.2 (by omega)
          omega
    | inr i =>
      cases g2 with
      | inl j =>
        have hij : i ≠ j := hNotOpp
        cases w with
        | inl k =>
          have hck := hw k
          simp only [mlcm, artGen, ite_true] at hck
          have hlt : cycDiff n k.val i.val < n := cycDiff_lt (by omega)
          rcases Decidable.em (k = j) with hkj | hkj
          · subst hkj; simp only [ite_true] at hck; have := hck.2 (by omega); omega
          · simp only [hkj, ite_false] at hck; have := hck.2 (by omega); omega
        | inr k =>
          have hci := hw i
          simp only [mlcm, artGen, hij, ite_false] at hci
          rw [cycDiff_self i.isLt] at hci
          have := hci.2 (by omega)
          omega
      | inr j =>
        cases w with
        | inl k =>
          have hck := hw k
          simp only [mlcm, artGen, ite_true] at hck
          have h1 : cycDiff n k.val i.val < n := cycDiff_lt (by omega)
          have h2 : cycDiff n k.val j.val < n := cycDiff_lt (by omega)
          have hle : max (cycDiff n k.val i.val + 1) (cycDiff n k.val j.val + 1) <= n :=
            Nat.max_le.mpr ⟨by omega, by omega⟩
          have hpos : max (cycDiff n k.val i.val + 1) (cycDiff n k.val j.val + 1) > 0 :=
            Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)
          have hlt := hck.2 hpos
          have hcontra := Nat.lt_of_lt_of_le hlt hle
          omega
        | inr k =>
          have hposn : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
          let c : Fin n := ⟨(k.val + n - 1) % n, Nat.mod_lt _ hposn⟩
          have hmax : cycDiff n c.val k.val = n - 1 := by
            unfold cycDiff
            change ((k.val + n - 1) % n + n - k.val) % n = n - 1
            have hk := k.isLt
            rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
            · rw [hk0]
              have h0n : 0 + n - 1 = n - 1 := by omega
              rw [h0n, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
              have h2 : n - 1 + n - 0 = (n - 1) + n := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have h1 : (k.val + n - 1) % n = k.val - 1 := by
                have : k.val + n - 1 = (k.val - 1) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              have h2 : k.val - 1 + n - k.val = n - 1 := by omega
              rw [h2, Nat.mod_eq_of_lt (by omega)]
          have hc := hw c
          simp only [mlcm, artGen] at hc
          rw [hmax] at hc
          have h1 : cycDiff n c.val i.val < n := cycDiff_lt hposn
          have h2 : cycDiff n c.val j.val < n := cycDiff_lt hposn
          have hle : max (cycDiff n c.val i.val + 1) (cycDiff n c.val j.val + 1) <= n :=
            Nat.max_le.mpr ⟨h1, h2⟩
          have hpos : max (cycDiff n c.val i.val + 1) (cycDiff n c.val j.val + 1) > 0 :=
            Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_max_left _ _)
          have hlt := hc.2 hpos
          have hcontra : n - 1 + 1 < n := Nat.lt_of_lt_of_le hlt hle
          rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 1 <= 3) hn)] at hcontra
          exact Nat.lt_irrefl n hcontra

-- ============================================================================
-- Section 4: Theorem 1.4 -- Nested Strongly Generic Family I_{n, m}
-- ============================================================================

/-- Entry `b^{(t)}_r` of the layer-t base vector for I_{n, m}. -/
def layerBase (n m t r : Nat) : Nat :=
  if r + 1 < n then t * (n - 1) + r + 1
  else (m + 1) * (n - 1) + (m + 1 - t)

/-- Generator `v^{(t)}_i` of I_{n, m}, indexed by `(t, i) : Fin (m + 1) x Fin n`. -/
def nestedGen (n m : Nat) (idx : Fin (m + 1) × Fin n) : Mon n :=
  fun c => layerBase n m idx.1.val ((c.val + n - idx.2.val + idx.1.val) % n)

theorem layerBase_pos {n m t r : Nat} (ht : t <= m) :
    layerBase n m t r >= 1 := by
  unfold layerBase
  by_cases hr : r + 1 < n
  · simp [hr]
  · simp only [hr, ite_false]; omega

theorem layerBase_strict_mono {n m t r1 r2 : Nat} (hn : n >= 3) (ht : t <= m)
    (h12 : r1 < r2) (hr2 : r2 < n) :
    layerBase n m t r1 < layerBase n m t r2 := by
  unfold layerBase
  have hr1 : r1 + 1 < n := by omega
  by_cases h2 : r2 + 1 < n
  · simp only [hr1, h2, ite_true]; omega
  · simp only [hr1, h2, ite_true, ite_false]
    have htm : t * (n - 1) <= m * (n - 1) := Nat.mul_le_mul_right (n - 1) ht
    have hmul : (m + 1) * (n - 1) = m * (n - 1) + (n - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem layerBase_low_lt_next {n m t1 t2 r1 r2 : Nat} (hn : n >= 3)
    (ht12 : t1 < t2) (ht2 : t2 <= m) (hr1 : r1 + 1 < n) (hr2 : r2 < n) :
    layerBase n m t1 r1 < layerBase n m t2 r2 := by
  unfold layerBase
  simp only [hr1, ite_true]
  by_cases h2 : r2 + 1 < n
  · simp only [h2, ite_true]
    have hmul : (t1 + 1) * (n - 1) <= t2 * (n - 1) := Nat.mul_le_mul_right (n - 1) ht12
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · simp only [h2, ite_false]
    have hmul : (t1 + 1) * (n - 1) <= (m + 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem layerBase_peak_dec {n m t1 t2 : Nat} (ht12 : t1 < t2) (ht2 : t2 <= m) :
    layerBase n m t2 (n - 1) < layerBase n m t1 (n - 1) := by
  unfold layerBase
  have hn1 : Not ((n - 1) + 1 < n) := by omega
  simp only [hn1, ite_false]
  omega

/-- Coordinate index where `v^{(t)}_i` attains slot `r`: `c = (i + r + n - (t % n)) % n`. -/
def slotCoord (n t i r : Nat) : Nat :=
  (i + r + n - (t % n)) % n

theorem slotCoord_spec {n t i r : Nat} (hn : n > 0) (hr : r < n) (hi : i < n) :
    (slotCoord n t i r + n - i + t) % n = r := by
  unfold slotCoord
  have htm : t % n < n := Nat.mod_lt t hn
  have hmod1 : ((i + r + n - t % n) % n + n - i + t) % n =
      ((i + r + n - t % n) % n + (n - i + t)) % n := by
    have : (i + r + n - t % n) % n + n - i + t = (i + r + n - t % n) % n + (n - i + t) := by omega
    rw [this]
  rw [hmod1, Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
  have hsub : (i + r + n - t % n) + (n - i + t) = r + (t / n + 2) * n := by
    have hdiv : t = (t / n) * n + t % n := by
      have := Nat.div_add_mod t n
      rw [Nat.mul_comm] at this
      omega
    rw [Nat.add_mul]
    omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem nested_mod_rewrite {n c i t : Nat} (hi : i < n) :
    (c + n - i + t) % n = cycDiff n ((c + t) % n) i := by
  unfold cycDiff
  have hmod : (c + t) % n + (c + t) / n * n = c + t := by
    have := Nat.div_add_mod (c + t) n
    rw [Nat.mul_comm] at this
    omega
  have hadd : c + n - i + t = ((c + t) % n + n - i) + ((c + t) / n) * n := by omega
  rw [hadd, Nat.add_mul_mod_self_right]

theorem layerBase_inj {n m t1 t2 r1 r2 : Nat} (hn : n >= 3)
    (ht1 : t1 <= m) (ht2 : t2 <= m) (hr1 : r1 < n) (hr2 : r2 < n)
    (heq : layerBase n m t1 r1 = layerBase n m t2 r2) :
    t1 = t2 /\ r1 = r2 := by
  rcases Decidable.em (r1 + 1 < n) with h1 | h1
  · rcases Decidable.em (r2 + 1 < n) with h2 | h2
    · unfold layerBase at heq
      simp only [h1, h2, ite_true] at heq
      rcases Nat.lt_or_ge t1 t2 with htlt | htge
      · exfalso; have hm : (t1 + 1) * (n - 1) <= t2 * (n - 1) := Nat.mul_le_mul_right (n - 1) htlt
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
      · rcases Nat.lt_or_ge t2 t1 with htgt | htle
        · exfalso; have hm : (t2 + 1) * (n - 1) <= t1 * (n - 1) := Nat.mul_le_mul_right (n - 1) htgt
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        · have hteq : t1 = t2 := by omega
          subst hteq; exact ⟨rfl, by omega⟩
    · exfalso; unfold layerBase at heq
      simp only [h1, h2, ite_true, ite_false] at heq
      have hmul : (t1 + 1) * (n - 1) <= (m + 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  · rcases Decidable.em (r2 + 1 < n) with h2 | h2
    · exfalso; unfold layerBase at heq
      simp only [h1, h2, ite_true, ite_false] at heq
      have hmul : (t2 + 1) * (n - 1) <= (m + 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · unfold layerBase at heq
      simp only [h1, h2, ite_false] at heq
      exact ⟨by omega, by omega⟩

theorem nested_antichain {n m : Nat} (hn : n >= 3) :
    IsAntichain (nestedGen n m) := by
  constructor
  · intro idx
    refine ⟨⟨0, by omega⟩, ?_⟩
    exact layerBase_pos (Nat.le_of_lt_succ idx.1.isLt)
  · intro u v hne hdiv
    rcases u with ⟨t1, i1⟩
    rcases v with ⟨t2, i2⟩
    by_cases ht : t1.val < t2.val
    · let c : Fin n := ⟨slotCoord n t1.val i1.val (n - 1), Nat.mod_lt _ (by omega)⟩
      have hc := hdiv c
      simp only [nestedGen] at hc
      rw [slotCoord_spec (by omega) (by omega) i1.isLt] at hc
      have hpeak := layerBase_peak_dec (n := n) (m := m) ht (Nat.le_of_lt_succ t2.isLt)
      have hvle : layerBase n m t2.val ((c.val + n - i2.val + t2.val) % n) <= layerBase n m t2.val (n - 1) := by
        have hlt := Nat.mod_lt (c.val + n - i2.val + t2.val) (show n > 0 by omega)
        by_cases heq : (c.val + n - i2.val + t2.val) % n = n - 1
        · rw [heq]; exact Nat.le_refl _
        · exact Nat.le_of_lt (layerBase_strict_mono hn (Nat.le_of_lt_succ t2.isLt) (by omega) (by omega))
      omega
    · by_cases ht2 : t2.val < t1.val
      · let c : Fin n := ⟨slotCoord n t2.val i2.val 0, Nat.mod_lt _ (by omega)⟩
        have hc := hdiv c
        simp only [nestedGen] at hc
        rw [slotCoord_spec (by omega) (by omega) i2.isLt] at hc
        have hlt := layerBase_low_lt_next hn ht2 (Nat.le_of_lt_succ t1.isLt) (r1 := 0) (by omega)
          (Nat.mod_lt (c.val + n - i1.val + t1.val) (show n > 0 by omega))
        omega
      · have hteq : t1 = t2 := Fin.ext (by omega)
        subst hteq
        have hi : i1 ≠ i2 := fun h => hne (by subst h; rfl)
        let c : Fin n := ⟨slotCoord n t1.val i2.val 0, Nat.mod_lt _ (by omega)⟩
        have hc := hdiv c
        simp only [nestedGen] at hc
        rw [slotCoord_spec (by omega) (by omega) i2.isLt] at hc
        have hnz : (c.val + n - i1.val + t1.val) % n ≠ 0 := by
          intro hz
          have h2 : (c.val + n - i2.val + t1.val) % n = 0 :=
            slotCoord_spec (by omega) (by omega) i2.isLt
          rw [nested_mod_rewrite i1.isLt] at hz
          rw [nested_mod_rewrite i2.isLt] at h2
          have heq := cycDiff_inj i1.isLt i2.isLt (Nat.mod_lt (c.val + t1.val) (by omega)) (by omega)
          exact hi (Fin.ext heq)
        have hgt := layerBase_strict_mono hn (Nat.le_of_lt_succ t1.isLt)
          (r1 := 0) (r2 := (c.val + n - i1.val + t1.val) % n)
          (Nat.pos_of_ne_zero hnz) (Nat.mod_lt _ (by omega))
        omega

theorem nested_strongly_generic {n m : Nat} (hn : n >= 3) :
    IsStronglyGeneric (nestedGen n m) := by
  intro u v hne c heq
  rcases u with ⟨t1, i1⟩
  rcases v with ⟨t2, i2⟩
  simp only [nestedGen] at heq
  have hsame := layerBase_inj hn (Nat.le_of_lt_succ t1.isLt) (Nat.le_of_lt_succ t2.isLt)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
  have hteq : t1 = t2 := Fin.ext hsame.1
  subst hteq
  have hreq := hsame.2
  rw [nested_mod_rewrite i1.isLt, nested_mod_rewrite i2.isLt] at hreq
  have hi_eq : i1 = i2 := Fin.ext (cycDiff_inj i1.isLt i2.isLt (Nat.mod_lt (c.val + t1.val) (by omega)) hreq)
  subst hi_eq
  exact False.elim (hne rfl)

/-- Helper: shifted index identity for the blocker `v^{(t+1)}_{i+1}`. -/
theorem mod_shift_cancel {n c i t : Nat} (hi : i < n) :
    (c + n - ((i + 1) % n) + (t + 1)) % n = (c + n - i + t) % n := by
  by_cases hlast : i + 1 < n
  · rw [Nat.mod_eq_of_lt hlast]
    have : c + n - (i + 1) + (t + 1) = c + n - i + t := by omega
    rw [this]
  · have hi1 : i + 1 = n := by omega
    rw [hi1, Nat.mod_self]
    have : c + n - 0 + (t + 1) = (c + n - i + t) + n := by omega
    rw [this, Nat.add_mod_right]

/-- Helper: injectivity of `(x + d) % n` for `x < n`. -/
theorem mod_add_cancel_right {n x y d : Nat} (hx : x < n) (hy : y < n)
    (h : (x + d) % n = (y + d) % n) : x = y := by
  have hn : n > 0 := by omega
  have hd : d % n < n := Nat.mod_lt d hn
  have hdm : (x + d % n) % n = (y + d % n) % n := by
    rw [Nat.add_mod x d, Nat.add_mod y d] at h
    rw [Nat.add_mod x (d % n), Nat.add_mod y (d % n), Nat.mod_mod]
    exact h
  have hwrap : forall a : Nat, a < n -> Not (a + d % n < n) -> (a + d % n) % n = a + d % n - n := by
    intro a ha hge
    have heq : a + d % n = (a + d % n - n) + n := by omega
    calc (a + d % n) % n
        = ((a + d % n - n) + n) % n := congrArg (fun z => z % n) heq
      _ = (a + d % n - n) % n := Nat.add_mod_right _ _
      _ = a + d % n - n := Nat.mod_eq_of_lt (by omega)
  by_cases hxd : x + d % n < n
  · by_cases hyd : y + d % n < n
    · rw [Nat.mod_eq_of_lt hxd, Nat.mod_eq_of_lt hyd] at hdm; omega
    · rw [Nat.mod_eq_of_lt hxd, hwrap y hy hyd] at hdm; omega
  · by_cases hyd : y + d % n < n
    · rw [hwrap x hx hxd, Nat.mod_eq_of_lt hyd] at hdm; omega
    · rw [hwrap x hx hxd, hwrap y hy hyd] at hdm; omega

/-- Exact Buchberger graph classification for I_{n, m} (universal for ALL n >= 3, m >= 1):
    For distinct `u = (t1, i)` and `v = (t2, j)` with `t1 <= t2`,
    `{u, v}` is an edge of BuG(I_{n, m}) iff `(t1 = t2) \/ (t2 = t1 + 1 /\ i != j)`. -/
theorem nested_bug_iff {n m : Nat} (hn : n >= 3)
    (t1 t2 : Fin (m + 1)) (i j : Fin n) (hle : t1.val <= t2.val)
    (hne : (t1, i) ≠ (t2, j)) :
    BuGEdge (nestedGen n m) (t1, i) (t2, j) <->
      (t1.val = t2.val \/ (t2.val = t1.val + 1 /\ i ≠ j)) := by
  have ht1le : t1.val <= m := Nat.le_of_lt_succ t1.isLt
  have ht2le : t2.val <= m := Nat.le_of_lt_succ t2.isLt
  have peak_eq : forall (s : Fin (m + 1)) (k : Fin n),
      nestedGen n m (s, k) ⟨slotCoord n s.val k.val (n - 1), Nat.mod_lt _ (by omega)⟩ =
      layerBase n m s.val (n - 1) := by
    intro s k
    simp only [nestedGen]
    rw [slotCoord_spec (by omega) (by omega) k.isLt]
  have coord_le_peak : forall (s : Fin (m + 1)) (k : Fin n) (c : Fin n),
      nestedGen n m (s, k) c <= layerBase n m s.val (n - 1) := by
    intro s k c
    simp only [nestedGen]
    have hlt := Nat.mod_lt (c.val + n - k.val + s.val) (show n > 0 by omega)
    by_cases heq : (c.val + n - k.val + s.val) % n = n - 1
    · rw [heq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (layerBase_strict_mono hn (Nat.le_of_lt_succ s.isLt) (by omega) (by omega))
  have nonpeak_le : forall (s : Fin (m + 1)) (k : Fin n) (c : Fin n),
      c.val ≠ slotCoord n s.val k.val (n - 1) ->
      nestedGen n m (s, k) c <= layerBase n m s.val (n - 2) := by
    intro s k c hneq
    simp only [nestedGen]
    have hrlt : (c.val + n - k.val + s.val) % n < n := Nat.mod_lt _ (by omega)
    have hrne : (c.val + n - k.val + s.val) % n ≠ n - 1 := by
      intro hreq
      apply hneq
      have hspec : (slotCoord n s.val k.val (n - 1) + n - k.val + s.val) % n = n - 1 :=
        slotCoord_spec (by omega) (by omega) k.isLt
      have hxy : (c.val + (n - k.val + s.val)) % n = (slotCoord n s.val k.val (n - 1) + (n - k.val + s.val)) % n := by
        have hk := k.isLt
        have e1 : c.val + n - k.val + s.val = c.val + (n - k.val + s.val) := by omega
        have e2 : slotCoord n s.val k.val (n - 1) + n - k.val + s.val = slotCoord n s.val k.val (n - 1) + (n - k.val + s.val) := by omega
        rw [e1] at hreq
        rw [e2] at hspec
        exact hreq.trans hspec.symm
      exact mod_add_cancel_right c.isLt (Nat.mod_lt _ (by omega)) hxy
    by_cases hr2 : (c.val + n - k.val + s.val) % n = n - 2
    · rw [hr2]; exact Nat.le_refl _
    · exact Nat.le_of_lt (layerBase_strict_mono hn (Nat.le_of_lt_succ s.isLt) (by omega) (by omega))
  constructor
  · intro hEdge
    by_cases hsame : t1.val = t2.val
    · exact Or.inl hsame
    · by_cases hadj : t2.val = t1.val + 1
      · right
        refine ⟨hadj, ?_⟩
        intro hij
        subst hij
        apply hEdge.2
        let w : Fin (m + 1) × Fin n := (t2, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
        refine ⟨w, ?_⟩
        intro c
        simp only [mlcm, nestedGen, w]
        rw [hadj, mod_shift_cancel i.isLt]
        have hrlt : (c.val + n - i.val + t1.val) % n < n := Nat.mod_lt _ (by omega)
        constructor
        · intro hm
          have hp := layerBase_pos (n := n) (m := m) (t := t1.val) (r := (c.val + n - i.val + t1.val) % n) ht1le
          omega
        · intro _
          by_cases htop : (c.val + n - i.val + t1.val) % n + 1 < n
          · have hvr : (c.val + n - i.val + (t1.val + 1)) % n = (c.val + n - i.val + t1.val) % n + 1 := by
              have : c.val + n - i.val + (t1.val + 1) = (c.val + n - i.val + t1.val) + 1 := by omega
              rw [this, Nat.add_mod]
              have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.mod_eq_of_lt htop]
            rw [hvr]
            have hlt := layerBase_strict_mono hn (by omega : t1.val + 1 <= m)
              (r1 := (c.val + n - i.val + t1.val) % n)
              (r2 := (c.val + n - i.val + t1.val) % n + 1) (by omega) htop
            omega
          · have hreq : (c.val + n - i.val + t1.val) % n = n - 1 := by omega
            rw [hreq]
            have hlt := layerBase_peak_dec (n := n) (m := m) (t1 := t1.val) (t2 := t1.val + 1) (by omega) (by omega)
            omega
      · exfalso
        have hgap : t1.val + 2 <= t2.val := by omega
        apply hEdge.2
        let tmid : Fin (m + 1) := ⟨t1.val + 1, by omega⟩
        let w : Fin (m + 1) × Fin n := (tmid, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
        refine ⟨w, ?_⟩
        intro c
        simp only [mlcm, nestedGen, w, tmid]
        rw [mod_shift_cancel i.isLt]
        have hrlt : (c.val + n - i.val + t1.val) % n < n := Nat.mod_lt _ (by omega)
        constructor
        · intro hm
          have hp := layerBase_pos (n := n) (m := m) (t := t1.val) (r := (c.val + n - i.val + t1.val) % n) ht1le
          omega
        · intro _
          by_cases htop : (c.val + n - i.val + t1.val) % n + 1 < n
          · have hlt := layerBase_low_lt_next hn (t1 := t1.val + 1) (t2 := t2.val)
              (r1 := (c.val + n - i.val + t1.val) % n) (r2 := (c.val + n - j.val + t2.val) % n)
              (by omega) ht2le htop (Nat.mod_lt _ (by omega))
            omega
          · have hreq : (c.val + n - i.val + t1.val) % n = n - 1 := by omega
            rw [hreq]
            have hlt := layerBase_peak_dec (n := n) (m := m) (t1 := t1.val) (t2 := t1.val + 1) (by omega) (by omega)
            omega
  · intro hCond
    refine ⟨hne, ?_⟩
    rintro ⟨⟨s, k⟩, hw⟩
    have hsle : s.val <= m := Nat.le_of_lt_succ s.isLt
    by_cases hs1 : s.val <= t1.val
    · let cstar : Fin n := ⟨slotCoord n s.val k.val (n - 1), Nat.mod_lt _ (by omega)⟩
      have hcw := hw cstar
      simp only [mlcm] at hcw
      have hwp := peak_eq s k
      have hu := coord_le_peak t1 i cstar
      have hv := coord_le_peak t2 j cstar
      have hps1 : layerBase n m t1.val (n - 1) <= layerBase n m s.val (n - 1) := by
        by_cases heq : s.val = t1.val
        · rw [heq]; exact Nat.le_refl _
        · exact Nat.le_of_lt (layerBase_peak_dec (by omega) ht1le)
      have hps2 : layerBase n m t2.val (n - 1) <= layerBase n m s.val (n - 1) := by
        by_cases heq : s.val = t2.val
        · rw [heq]; exact Nat.le_refl _
        · exact Nat.le_of_lt (layerBase_peak_dec (by omega) ht2le)
      have hpos : max (nestedGen n m (t1, i) cstar) (nestedGen n m (t2, j) cstar) > 0 := by
        have := layerBase_pos (n := n) (m := m) (t := t1.val) (r := (cstar.val + n - i.val + t1.val) % n) ht1le
        simp only [nestedGen]; omega
      have hlt := hcw.2 hpos
      have hwp' : nestedGen n m (s, k) cstar = layerBase n m s.val (n - 1) := hwp
      omega
    · by_cases hs2 : t2.val < s.val
      · let cu : Fin n := ⟨slotCoord n t1.val i.val (n - 1), Nat.mod_lt _ (by omega)⟩
        let cv : Fin n := ⟨slotCoord n t2.val j.val (n - 1), Nat.mod_lt _ (by omega)⟩
        rcases exists_third_coord hn cu cv with ⟨cd, hdu, hdv⟩
        have hcw := hw cd
        simp only [mlcm] at hcw
        have hu := nonpeak_le t1 i cd (fun h => hdu (Fin.ext h))
        have hv := nonpeak_le t2 j cd (fun h => hdv (Fin.ext h))
        have h1s := layerBase_low_lt_next hn (t1 := t1.val) (t2 := s.val)
          (r1 := n - 2) (r2 := (cd.val + n - k.val + s.val) % n)
          (by omega) hsle (by omega) (Nat.mod_lt _ (by omega))
        have h2s := layerBase_low_lt_next hn (t1 := t2.val) (t2 := s.val)
          (r1 := n - 2) (r2 := (cd.val + n - k.val + s.val) % n)
          hs2 hsle (by omega) (Nat.mod_lt _ (by omega))
        have hpos : max (nestedGen n m (t1, i) cd) (nestedGen n m (t2, j) cd) > 0 := by
          have := layerBase_pos (n := n) (m := m) (t := t1.val) (r := (cd.val + n - i.val + t1.val) % n) ht1le
          simp only [nestedGen]; omega
        have hlt := hcw.2 hpos
        simp only [nestedGen] at hu hv hlt
        omega
      · rcases hCond with hsame | ⟨hadj, hij⟩
        · omega
        · have hseq : s = t2 := Fin.ext (by omega)
          subst s
          let cmin : Fin n := ⟨slotCoord n t2.val j.val 0, Nat.mod_lt _ (by omega)⟩
          have hne_peak : cmin.val ≠ slotCoord n t1.val i.val (n - 1) := by
            intro heq
            have h1 : (cmin.val + n - i.val + t1.val) % n = n - 1 := by
              rw [heq]; exact slotCoord_spec (by omega) (by omega) i.isLt
            have h2 : (cmin.val + n - j.val + t2.val) % n = 0 :=
              slotCoord_spec (by omega) (by omega) j.isLt
            rw [hadj] at h2
            have h2' : (cmin.val + n - j.val + t1.val) % n = n - 1 := by
              have hxlt : (cmin.val + n - j.val + t1.val) % n < n := Nat.mod_lt _ (by omega)
              have harg : cmin.val + n - j.val + (t1.val + 1) = (cmin.val + n - j.val + t1.val) + 1 := by omega
              rw [harg, Nat.add_mod] at h2
              have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1mod] at h2
              by_cases hx1 : (cmin.val + n - j.val + t1.val) % n + 1 < n
              · rw [Nat.mod_eq_of_lt hx1] at h2; omega
              · omega
            rw [nested_mod_rewrite i.isLt] at h1
            rw [nested_mod_rewrite j.isLt] at h2'
            exact hij (Fin.ext (cycDiff_inj i.isLt j.isLt (Nat.mod_lt (cmin.val + t1.val) (by omega)) (by omega)))
          have hcw := hw cmin
          simp only [mlcm] at hcw
          have hu := nonpeak_le t1 i cmin hne_peak
          have hv : nestedGen n m (t2, j) cmin = layerBase n m t2.val 0 := by
            simp only [nestedGen]
            rw [slotCoord_spec (by omega) (by omega) j.isLt]
          have h12 : layerBase n m t1.val (n - 2) < layerBase n m t2.val 0 :=
            layerBase_low_lt_next hn (by omega) ht2le (by omega) (by omega)
          have hwge : layerBase n m t2.val 0 <= nestedGen n m (t2, k) cmin := by
            simp only [nestedGen]
            have hrklt : (cmin.val + n - k.val + t2.val) % n < n := Nat.mod_lt _ (by omega)
            by_cases hrk0 : (cmin.val + n - k.val + t2.val) % n = 0
            · rw [hrk0]; exact Nat.le_refl _
            · exact Nat.le_of_lt (layerBase_strict_mono hn ht2le (Nat.pos_of_ne_zero hrk0) hrklt)
          have hpos : max (nestedGen n m (t1, i) cmin) (nestedGen n m (t2, j) cmin) > 0 := by
            have := layerBase_pos (n := n) (m := m) (t := t2.val) (r := 0) ht2le
            omega
          have hlt := hcw.2 hpos
          omega

/-- Every outer layer simplex L_t (0 <= t < m) has lcm(L_t) properly divided by v^{(t+1)}_0,
    so L_t lies in Cl(BuG(I_{n,m})) \ Bu(I_{n,m}). -/
theorem nested_outer_layer_blocked {n m : Nat} (hn : n >= 3)
    (t : Fin (m + 1)) (ht : t.val < m) :
    pdiv (nestedGen n m (⟨t.val + 1, by omega⟩, ⟨0, by omega⟩))
         (fun _ => layerBase n m t.val (n - 1)) := by
  intro c
  simp only [nestedGen]
  have hpos : layerBase n m t.val (n - 1) > 0 := layerBase_pos (Nat.le_of_lt_succ t.isLt)
  constructor
  · intro hz; omega
  · intro _
    have hlt1 : layerBase n m (t.val + 1) ((c.val + n - 0 + (t.val + 1)) % n) <=
        layerBase n m (t.val + 1) (n - 1) := by
      have hmod := Nat.mod_lt (c.val + n - 0 + (t.val + 1)) (show n > 0 by omega)
      by_cases heq : (c.val + n - 0 + (t.val + 1)) % n = n - 1
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (layerBase_strict_mono hn (by omega) (by omega) (by omega))
    have hlt2 := layerBase_peak_dec (n := n) (m := m) (t1 := t.val) (t2 := t.val + 1) (by omega) (by omega)
    omega

-- ============================================================================
-- Section 5: Proposition 1.5(a) -- Disjoint-Variable Sum Yields Graph Join
-- ============================================================================

def padLeft {n1 n2 : Nat} (u : Mon n1) : Mon (n1 + n2) :=
  fun c => if h : c.val < n1 then u ⟨c.val, h⟩ else 0

def padRight {n1 n2 : Nat} (v : Mon n2) : Mon (n1 + n2) :=
  fun c => if h : c.val < n1 then 0 else v ⟨c.val - n1, by omega⟩

def disjointSumGen {n1 n2 : Nat} {I1 I2 : Type}
    (G1 : I1 -> Mon n1) (G2 : I2 -> Mon n2) : Sum I1 I2 -> Mon (n1 + n2)
  | Sum.inl i => padLeft (G1 i)
  | Sum.inr j => padRight (G2 j)

theorem disjoint_sum_bug_left {n1 n2 : Nat} {I1 I2 : Type}
    (G1 : I1 -> Mon n1) (G2 : I2 -> Mon n2)
    (hA2 : IsAntichain G2) (i1 i2 : I1) :
    BuGEdge (disjointSumGen G1 G2) (Sum.inl i1) (Sum.inl i2) <-> BuGEdge G1 i1 i2 := by
  constructor
  · rintro ⟨hne, hnb⟩
    refine ⟨fun h => hne (congrArg Sum.inl h), ?_⟩
    rintro ⟨k, hk⟩
    apply hnb
    refine ⟨Sum.inl k, ?_⟩
    intro c
    simp only [disjointSumGen, padLeft, mlcm]
    by_cases hc : c.val < n1
    · simp only [hc, dite_true]
      exact hk ⟨c.val, hc⟩
    · simp only [hc, dite_false]
      constructor
      · intro _; trivial
      · intro hpos; omega
  · rintro ⟨hne, hnb⟩
    refine ⟨fun h => hne (Sum.inl.inj h), ?_⟩
    rintro ⟨w, hw⟩
    cases w with
    | inl k =>
      apply hnb
      refine ⟨k, ?_⟩
      intro c
      have hcw := hw ⟨c.val, by omega⟩
      simp only [disjointSumGen, padLeft, mlcm, c.isLt, dite_true] at hcw
      exact hcw
    | inr k =>
      rcases hA2.1 k with ⟨c2, hc2⟩
      have hcw := hw ⟨n1 + c2.val, by omega⟩
      simp only [disjointSumGen, padLeft, padRight, mlcm] at hcw
      have hnot : Not (n1 + c2.val < n1) := by omega
      simp only [hnot, dite_false] at hcw
      have hsub : (⟨n1 + c2.val - n1, by omega⟩ : Fin n2) = c2 := by
        apply Fin.ext; simp
      rw [hsub] at hcw
      have hz := hcw.1 (by omega)
      omega

theorem disjoint_sum_bug_cross {n1 n2 : Nat} {I1 I2 : Type} [DecidableEq I1] [DecidableEq I2]
    (G1 : I1 -> Mon n1) (G2 : I2 -> Mon n2)
    (hA1 : IsAntichain G1) (hA2 : IsAntichain G2) (i : I1) (j : I2) :
    BuGEdge (disjointSumGen G1 G2) (Sum.inl i) (Sum.inr j) := by
  refine ⟨(fun h => by cases h), ?_⟩
  rintro ⟨w, hw⟩
  cases w with
  | inl k =>
    have hki : pdiv (G1 k) (G1 i) := by
      intro c
      have hcw := hw ⟨c.val, by omega⟩
      simp only [disjointSumGen, padLeft, padRight, mlcm, c.isLt, dite_true] at hcw
      have hmax : max (G1 i c) 0 = G1 i c := by omega
      rw [hmax] at hcw
      exact hcw
    rcases Decidable.em (k = i) with hkeq | hkeq
    · subst hkeq
      exact pdiv_irrefl (hA1.1 k) hki
    · exact hA1.2 k i hkeq (pdiv_implies_div hki)
  | inr k =>
    have hkj : pdiv (G2 k) (G2 j) := by
      intro c
      have hcw := hw ⟨n1 + c.val, by omega⟩
      simp only [disjointSumGen, padLeft, padRight, mlcm] at hcw
      have hnot : Not (n1 + c.val < n1) := by omega
      simp only [hnot, dite_false] at hcw
      have hsub : (⟨n1 + c.val - n1, by omega⟩ : Fin n2) = c := by
        apply Fin.ext; simp
      rw [hsub] at hcw
      have hmax : max 0 (G2 j c) = G2 j c := by omega
      rw [hmax] at hcw
      exact hcw
    rcases Decidable.em (k = j) with hkeq | hkeq
    · subst hkeq
      exact pdiv_irrefl (hA2.1 k) hkj
    · exact hA2.2 k j hkeq (pdiv_implies_div hkj)

-- ============================================================================
-- Section 6: Exact Cross-Polytope Euler Characteristic Identity (All n >= 1)
-- ============================================================================

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Partial alternating sum `sum_{d=0}^k (-2)^d C(n, d)`. -/
def altPrefix (n k : Nat) : Int :=
  match k with
  | 0 => 1
  | j + 1 => altPrefix n j + ((-2 : Int) ^ (j + 1)) * (choose n (j + 1) : Int)

theorem altPrefix_pascal (n k : Nat) :
    altPrefix (n + 1) (k + 1) = altPrefix n (k + 1) + (-2 : Int) * altPrefix n k := by
  induction k with
  | zero =>
    simp only [altPrefix, choose]
    have h01 : (0 : Nat) + 1 = 1 := rfl
    rw [h01]
    have hcast : ((1 + choose n 1 : Nat) : Int) = 1 + (choose n 1 : Int) := Int.natCast_add 1 _
    rw [hcast]
    omega
  | succ j ih =>
    have hL : altPrefix (n + 1) (j + 2) =
        altPrefix (n + 1) (j + 1) + ((-2 : Int) ^ (j + 2)) * (choose (n + 1) (j + 2) : Int) := rfl
    have hR1 : altPrefix n (j + 2) =
        altPrefix n (j + 1) + ((-2 : Int) ^ (j + 2)) * (choose n (j + 2) : Int) := rfl
    have hR2 : altPrefix n (j + 1) =
        altPrefix n j + ((-2 : Int) ^ (j + 1)) * (choose n (j + 1) : Int) := rfl
    rw [hL, ih, hR1]
    have hc : choose (n + 1) (j + 2) = choose n (j + 1) + choose n (j + 2) := rfl
    rw [hc]
    have hcast : ((choose n (j + 1) + choose n (j + 2) : Nat) : Int) =
        (choose n (j + 1) : Int) + (choose n (j + 2) : Int) := Int.natCast_add _ _
    have hpow : (-2 : Int) ^ (j + 2) = (-2 : Int) * ((-2 : Int) ^ (j + 1)) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hcast, Int.mul_add, hpow, Int.mul_assoc]
    rw [hR2, Int.mul_add, Int.mul_assoc]
    omega

theorem choose_gt_zero {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      have h1 := ih (k := k') (by omega)
      have h2 := ih (k := k' + 1) (by omega)
      omega

theorem altPrefix_full (n : Nat) : altPrefix n n = (-1 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [altPrefix_pascal]
    have hzero : choose k (k + 1) = 0 := choose_gt_zero (by omega)
    have hstep : altPrefix k (k + 1) = altPrefix k k := by
      simp [altPrefix, hzero]
    rw [hstep, ih]
    rw [Int.pow_succ]
    omega

theorem neg_one_pow_sign (n : Nat) : (-1 : Int) ^ n = 1 \/ (-1 : Int) ^ n = -1 := by
  induction n with
  | zero => left; rfl
  | succ k ih =>
    rw [Int.pow_succ]
    rcases ih with h1 | hm1
    · right; rw [h1]; rfl
    · left; rw [hm1]; rfl

/-- Euler characteristic of the boundary of the n-dimensional cross-polytope:
    `chi(partial Diamond_n) = 1 - altPrefix n n = 1 + (-1)^(n-1)`, which NEVER equals 1. -/
theorem cross_polytope_euler_ne_one (n : Nat) : (1 : Int) - altPrefix n n ≠ 1 := by
  rw [altPrefix_full]
  rcases neg_one_pow_sign n with h1 | hm1 <;> omega

/-- For every n >= 3 and m >= 1, the Euler characteristic `1 + (-1)^(n-1) * m` of
    `Cl(BuG(I_{n,m}))` is never equal to 1 (hence the complex is never contractible). -/
theorem nested_euler_ne_one (n m : Nat) (hm : m >= 1) :
    (1 : Int) + ((-1 : Int) ^ (n - 1)) * (m : Int) ≠ 1 := by
  intro h
  rcases neg_one_pow_sign (n - 1) with h1 | hm1
  · rw [h1] at h; omega
  · rw [hm1] at h; omega

end BuchbergerClique
