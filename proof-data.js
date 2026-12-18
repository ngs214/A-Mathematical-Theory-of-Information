const PROOFS = [
  {
    "id": "P1",
    "title": "The four-point channel and a noiseless bit",
    "zh": "四点信道与一个无噪声比特",
    "page": 6,
    "file": "sections/substitution.tex",
    "start": 19,
    "end": 29,
    "label": "prop:four-point-lists",
    "note": "任意有限随机种子的成功率上界。单个编码器在全部预算下取得，预算零也成立。Fin M 从零开始，严格小于 2L 实现 min(M,2L)。",
    "decls": [
      {
        "name": "Info.four_point_lists",
        "module": "Information.Four",
        "type": "@Info.four_point_lists : ∀ {M : ℕ} (p : Info.Law (Fin M)),\n  Antitone p.p → Info.OptimalLists Info.four p ∧ Info.OptimalLists (Info.idChan (Fin 2)) p",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.OptimalLists",
        "module": "Information.Four",
        "type": "@Info.OptimalLists : {M : ℕ} → {I Y : Type} → [inst : Fintype Y] → Info.Channel I Y → Info.Law (Fin M) → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.top_bound",
        "module": "Information.Four",
        "type": "@Info.top_bound : ∀ {M : ℕ} (p : Info.Law (Fin M)),\n  Antitone p.p →\n    ∀ (n : ℕ) (q : Fin M → ℝ),\n      (∀ (i : Fin M), 0 ≤ q i) → (∀ (i : Fin M), q i ≤ 1) → ∑ i, q i ≤ ↑n → ∑ i, p.p i * q i ≤ Info.firstMass p n",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.budget",
        "module": "Information.Four",
        "type": "@Info.budget : ∀ {M L : ℕ} {I Y : Type} [inst : Fintype Y] (A : Info.Channel I Y) (e : Fin M → I)\n  (d : Y → Finset (Fin M)),\n  (∀ (y : Y), (d y).card ≤ L) →\n    ∀ {c : ℝ}, 0 ≤ c → (∀ (i : I) (y : Y), (A i).p y ≤ c) → ∑ i, Info.hit A e d i ≤ ↑(Fintype.card Y) * (↑L * c)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "D1",
    "title": "Substitutability",
    "zh": "可替代性",
    "page": 7,
    "file": "sections/substitution.tex",
    "start": 89,
    "end": 100,
    "label": "def:substitutability",
    "note": "答案字母表随延续变化，比较整个输出律。",
    "decls": [
      {
        "name": "Info.Obs.Family",
        "module": "Information.Classes",
        "type": "Info.Obs.Family : Type → Type → Type 1",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.same",
        "module": "Information.Classes",
        "type": "@Info.Obs.same : {X A : Type} → Info.Obs.Family X A → X → X → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.classes",
        "module": "Information.Classes",
        "type": "@Info.Obs.classes : {X A : Type} → Info.Obs.Family X A → Setoid X",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.Q",
        "module": "Information.Classes",
        "type": "@Info.Obs.Q : {X A : Type} → (D : Info.Obs.Family X A) → X → Info.Obs.Record D",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.determines",
        "module": "Information.Classes",
        "type": "@Info.Obs.determines : ∀ {X A : Type} (D : Info.Obs.Family X A) (x y : X),\n  Info.Obs.Q D x = Info.Obs.Q D y ↔ Info.Obs.same D x y",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Interchange.Family",
        "module": "Information.GeneralClasses",
        "type": "Info.Interchange.Family : Type u_1 → Type u_2 → Type (max (max u_1 u_2) (u_3 + 1))",
        "axioms": []
      },
      {
        "name": "Info.Interchange.exact_class",
        "module": "Information.GeneralClasses",
        "type": "@Info.Interchange.exact_class : ∀ {X : Type u_1} {A : Type u_2} (F : Info.Interchange.Family X A) (x y : X),\n  Info.Interchange.Q F x = Info.Interchange.Q F y ↔ ∀ (a : A), F.run a x = F.run a y",
        "axioms": [
          "Quot.sound"
        ]
      },
      {
        "name": "Info.Interchange.specializes",
        "module": "Information.GeneralClasses",
        "type": "@Info.Interchange.specializes : ∀ {X A : Type} (D : Info.Obs.Family X A) (x y : X),\n  Info.Interchange.Q (Info.Interchange.finite D) x = Info.Interchange.Q (Info.Interchange.finite D) y ↔\n    Info.Obs.Q D x = Info.Obs.Q D y",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L1",
    "title": "Recursive substitution",
    "zh": "递归替代",
    "page": 7,
    "file": "sections/substitution.tex",
    "start": 113,
    "end": 121,
    "label": "lem:recursive",
    "note": "前置族包含复合延续，允许同一答案律的类型传输。唯一映射定义在实际商类上。",
    "decls": [
      {
        "name": "Info.Interchange.Closed",
        "module": "Information.GeneralClasses",
        "type": "@Info.Interchange.Closed : {X Y : Type u_1} →\n  {A B : Type u_2} → Info.Interchange.Family X A → Info.Interchange.Family Y B → (X → Y) → Prop",
        "axioms": []
      },
      {
        "name": "Info.Interchange.recursive",
        "module": "Information.GeneralClasses",
        "type": "@Info.Interchange.recursive : ∀ {X Y : Type u_1} {A B : Type u_2} (F : Info.Interchange.Family X A)\n  (G : Info.Interchange.Family Y B) (h : X → Y),\n  Info.Interchange.Closed F G h → ∃! k, Info.Interchange.Q G ∘ h = k ∘ Info.Interchange.Q F",
        "axioms": [
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Interchange.minimal",
        "module": "Information.GeneralClasses",
        "type": "@Info.Interchange.minimal : ∀ {X Y : Type u_1} {A : Type u_2} (F : Info.Interchange.Family X A) (T : X → Y),\n  (∀ (x y : X), T x = T y → ∀ (a : A), F.run a x = F.run a y) ↔\n    ∃! f, ∀ (x : X), f ⟨T x, Exists.intro x rfl⟩ = Info.Interchange.Q F x",
        "axioms": [
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.Closed",
        "module": "Information.Classes",
        "type": "@Info.Obs.Closed : {X Y A B : Type} → Info.Obs.Family X A → Info.Obs.Family Y B → (X → Y) → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.closure_preserves",
        "module": "Information.Classes",
        "type": "@Info.Obs.closure_preserves : ∀ {X Y A B : Type} {D : Info.Obs.Family X A} {E : Info.Obs.Family Y B} {h : X → Y},\n  Info.Obs.Closed D E h → Info.Obs.Preserves D E h",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.recursive",
        "module": "Information.Classes",
        "type": "@Info.Obs.recursive : ∀ {X Y A B : Type} {D : Info.Obs.Family X A} {E : Info.Obs.Family Y B} {h : X → Y},\n  Info.Obs.Closed D E h → ∃! g, Info.Obs.Q E ∘ h = g ∘ Info.Obs.Q D",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.minimal",
        "module": "Information.Classes",
        "type": "@Info.Obs.minimal : ∀ {X Y A : Type} (D : Info.Obs.Family X A) (T : X → Y),\n  Info.Obs.sufficient D (Info.Obs.Q D) ∧\n    (Info.Obs.sufficient D T ↔ ∃! f, ∀ (x : X), f ⟨T x, Exists.intro x rfl⟩ = Info.Obs.Q D x)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.successive",
        "module": "Information.Classes",
        "type": "@Info.Obs.successive : ∀ {X Y Z A B C : Type} {D : Info.Obs.Family X A} {E : Info.Obs.Family Y B}\n  {F : Info.Obs.Family Z C} {h : X → Y} {g : Y → Z} (hh : Info.Obs.Preserves D E h) (hg : Info.Obs.Preserves E F g),\n  (Info.Obs.lift (g ∘ h) fun x y e => hg (h x) (h y) (hh x y e)) = Info.Obs.lift g hg ∘ Info.Obs.lift h hh",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.two_args",
        "module": "Information.Classes",
        "type": "@Info.Obs.two_args : ∀ {X Y Z A B C : Type} {D : Info.Obs.Family X A} {E : Info.Obs.Family Y B}\n  {F : Info.Obs.Family Z C} (f : X → Y → Z),\n  (∀ (y : Y), Info.Obs.Preserves D F fun x => f x y) →\n    (∀ (x : X), Info.Obs.Preserves E F (f x)) →\n      ∀ {x x' : X} {y y' : Y}, Info.Obs.same D x x' → Info.Obs.same E y y' → Info.Obs.same F (f x y) (f x' y')",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.merged",
        "module": "Information.Classes",
        "type": "@Info.Obs.merged : ∀ {X Y A B : Type} {D : Info.Obs.Family X A} {E : Info.Obs.Family Y B} {h : X → Y} {x y : X},\n  ¬Info.Obs.same D x y → Info.Obs.same E (h x) (h y) → ¬∃ g, Info.Obs.Q D = g ∘ Info.Obs.Q E ∘ h",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "D2",
    "title": "Simulation overlap and substitution loss",
    "zh": "模拟重叠度与替代损失",
    "page": 9,
    "file": "sections/substitution.tex",
    "start": 256,
    "end": 263,
    "label": "def:overlap",
    "note": "先取模拟再最坏输入，独立证明两层极值可达和单位价格的总变差。",
    "decls": [
      {
        "name": "Info.Sim",
        "module": "Information.Basic",
        "type": "@Info.Sim : {Y Z S I : Type} → [inst : Fintype Y] → [inst_1 : Fintype Z] → Info.Channel I Y → Info.Channel S Z → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.overlap",
        "module": "Information.Basic",
        "type": "@Info.overlap : {Y Z S I : Type} →\n  [inst : Fintype Y] → [inst_1 : Fintype Z] → ℝ → Info.Channel I Y → Info.Channel S Z → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.loss",
        "module": "Information.Basic",
        "type": "@Info.loss : {Y Z S I : Type} → [inst : Fintype Y] → [inst_1 : Fintype Z] → ℝ → Info.Channel I Y → Info.Channel S Z → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.common",
        "module": "Information.Basic",
        "type": "@Info.common : {X : Type} → [inst : Fintype X] → ℝ → Info.Law X → Info.Law X → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.loss_game",
        "module": "Information.Loss",
        "type": "@Info.loss_game : ∀ {I Y S Z : Type} [inst : Fintype I] [inst : Fintype Y] [inst_1 : Fintype S] [inst_2 : Fintype Z]\n  [inst_3 : Nonempty S] [inst_4 : Nonempty I] [inst_5 : Nonempty Z] (t : ℝ) (A : Info.Channel I Y)\n  (B : Info.Channel S Z),\n  (∃ C, Info.Sim A C ∧ Info.worst t B C = Info.loss t A B) ∧\n    (∀ (C : Info.Channel S Z), Info.Sim A C → Info.loss t A B ≤ Info.worst t B C) ∧\n      ∃ q, ∀ (r : Info.Rule I Y S Z), Info.loss t A B ≤ ∑ j, q.p j * Info.test t B (Info.play A r) j",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.worst_eq",
        "module": "Information.Loss",
        "type": "@Info.worst_eq : ∀ {S Z : Type} [inst : Fintype S] [inst_1 : Fintype Z] [inst_2 : Nonempty S] (t : ℝ)\n  (B C : Info.Channel S Z), Info.worst t B C = 1 - sInf (Set.range fun s => Info.common t (B s) (C s))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.tv_common",
        "module": "Information.Loss",
        "type": "@Info.tv_common : ∀ {Z : Type} [inst : Fintype Z] (p q : Info.Law Z), Info.TV p q = 1 - Info.common 1 p q",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.drawLaw",
        "module": "Information.Draws",
        "type": "@Info.drawLaw : {Ω : Type u_1} →\n  [inst : MeasurableSpace Ω] →\n    (μ : MeasureTheory.Measure Ω) →\n      [inst_1 : MeasureTheory.IsProbabilityMeasure μ] →\n        {R : Type} → [inst_2 : Fintype R] → (r : Ω → R) → (∀ (i : R), MeasurableSet {w | r w = i}) → Info.Law R",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.draw_sim",
        "module": "Information.Draws",
        "type": "@Info.draw_sim : ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)\n  [inst_1 : MeasureTheory.IsProbabilityMeasure μ] {I Y S Z : Type} [inst_2 : Fintype I] [inst_3 : Fintype Y]\n  [inst_4 : Fintype S] [inst_5 : Fintype Z] (A : Info.Channel I Y) (B : Info.Channel S Z) (r : Ω → Info.Rule I Y S Z),\n  (∀ (i : Info.Rule I Y S Z), MeasurableSet {w | r w = i}) →\n    (∀ (s : S) (z : Z), (B s).p z = ∑ i, μ.real {w | r w = i} * (Info.play A i s).p z) → Info.Sim A B",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.sim_mix",
        "module": "Information.Loss",
        "type": "@Info.sim_mix : ∀ {I Y S Z : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype S] [inst_3 : Fintype Z]\n  (A : Info.Channel I Y) (B : Info.Channel S Z),\n  Info.Sim A B ↔ ∃ w, ∀ (s : S) (z : Z), (B s).p z = (Info.combine w (Info.play A) s).p z",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T1",
    "title": "Substitution and guessing",
    "zh": "替代与猜测",
    "page": 10,
    "file": "sections/substitution.tex",
    "start": 294,
    "end": 319,
    "label": "thm:operational",
    "note": "任意有限非空 V 取 Fin k 即原文。策略各自极大化，联合分布非负含零行，V 不少于输出数时恢复未分组损失。",
    "decls": [
      {
        "name": "Info.operational",
        "module": "Information.Operational",
        "type": "@Info.operational : ∀ {I Y S Z : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype S] [inst_3 : Fintype Z]\n  [inst_4 : Nonempty S] [inst_5 : Nonempty I] (V : Type) [inst_6 : Fintype V] [inst_7 : Nonempty V] (t : ℝ),\n  0 < t →\n    ∀ (A : Info.Channel I Y) (B : Info.Channel S Z),\n      (∀ (X U : Type) [inst_8 : Fintype X] [inst_9 : Fintype U] [inst_10 : Nonempty X] [inst_11 : Nonempty U],\n          Fintype.card U ≤ Fintype.card V →\n            (∀ (D : Info.Task X U), Info.H B D.matrix - t * Info.H A D.matrix ≤ Info.restricted V t A B) ∧\n              ∀ (p : Info.Law (X × U)), Info.guessGap t A B p ≤ Info.restricted V t A B) ∧\n        (∃ D, Info.H B D.matrix - t * Info.H A D.matrix = Info.restricted V t A B) ∧\n          ∃ p, Info.guessGap t A B p = Info.restricted V t A B",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.unrestricted",
        "module": "Information.Unrestricted",
        "type": "@Info.unrestricted : ∀ {I Y S Z : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype S]\n  [inst_3 : Fintype Z] [inst_4 : Nonempty S] [inst_5 : Nonempty I] [inst_6 : Nonempty Z] (A : Info.Channel I Y)\n  (B : Info.Channel S Z),\n  IsLeast {v | ∃ C, Info.Sim A C ∧ v = Info.peak fun s => Info.TV (B s) (C s)} (Info.loss 1 A B) ∧\n    (∀ (X U : Type) [inst_7 : Fintype X] [inst_8 : Fintype U] [inst_9 : Nonempty X] [inst_10 : Nonempty U],\n        (∀ (D : Info.Task X U), Info.H B D.matrix - Info.H A D.matrix ≤ Info.loss 1 A B) ∧\n          ∀ (p : Info.Law (X × U)),\n            (Info.H B (Info.joint p) - Info.H A (Info.joint p)) / Info.N (Info.joint p) ≤ Info.loss 1 A B) ∧\n      (∃ D, Info.H B D.matrix - Info.H A D.matrix = Info.loss 1 A B) ∧\n        ∃ p, (Info.H B (Info.joint p) - Info.H A (Info.joint p)) / Info.N (Info.joint p) = Info.loss 1 A B",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.unit_price",
        "module": "Information.Operational",
        "type": "@Info.unit_price : ∀ {I Y S Z : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype S] [inst_3 : Fintype Z]\n  [inst_4 : Nonempty S] [inst_5 : Nonempty I] (V : Type) [inst_6 : Fintype V] [inst_7 : Nonempty V]\n  (A : Info.Channel I Y) (B : Info.Channel S Z),\n  (∀ (X U : Type) [inst_8 : Fintype X] [inst_9 : Fintype U] [inst_10 : Nonempty X] [inst_11 : Nonempty U],\n      Fintype.card U ≤ Fintype.card V →\n        ∀ (p : Info.Law (X × U)),\n          (Info.H B (Info.joint p) - Info.H A (Info.joint p)) / Info.N (Info.joint p) ≤ Info.restricted V 1 A B) ∧\n    ∃ p, (Info.H B (Info.joint p) - Info.H A (Info.joint p)) / Info.N (Info.joint p) = Info.restricted V 1 A B",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.restrict_full",
        "module": "Information.Dual",
        "type": "@Info.restrict_full : ∀ {I Y S Z V : Type} [inst : Fintype I] [inst : Fintype Y] [inst_1 : Fintype S]\n  [inst_2 : Fintype Z] [inst_3 : Fintype V] [inst_4 : Nonempty S] [inst_5 : Nonempty I] [inst_6 : Nonempty V]\n  [inst_7 : Nonempty Z] (t : ℝ),\n  0 ≤ t →\n    ∀ (A : Info.Channel I Y) (B : Info.Channel S Z),\n      Fintype.card Z ≤ Fintype.card V → Info.restricted V t A B = Info.loss t A B",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.prior_pos",
        "module": "Information.Operational",
        "type": "@Info.prior_pos : ∀ {X U : Type} [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Nonempty X] [inst_3 : Nonempty U]\n  (p : Info.Law (X × U)), 0 < Info.N (Info.joint p)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.direct",
        "module": "Information.Decision",
        "type": "@Info.direct : ∀ {X U : Type} [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Nonempty U] (F : X → U → ℝ)\n  [inst_3 : Nonempty X], Info.H (Info.idChan X) F = Info.N F",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.H_attain",
        "module": "Information.Decision",
        "type": "@Info.H_attain : ∀ {I Y X U : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype X] [inst_3 : Fintype U]\n  [inst_4 : Nonempty I] [inst_5 : Nonempty U] (A : Info.Channel I Y) (F : X → U → ℝ),\n  ∃ C, Info.Sim A C ∧ Info.H A F = Info.dot F C",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.through",
        "module": "Information.Decision",
        "type": "@Info.through : ∀ {I Y X U : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype X] [inst_3 : Fintype U]\n  [inst_4 : Nonempty I] [inst_5 : Nonempty U] {A : Info.Channel I Y} {C : Info.Channel X U} (F : X → U → ℝ),\n  Info.Sim A C → Info.dot F C ≤ Info.H A F",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.loss_game",
        "module": "Information.Loss",
        "type": "@Info.loss_game : ∀ {I Y S Z : Type} [inst : Fintype I] [inst : Fintype Y] [inst_1 : Fintype S] [inst_2 : Fintype Z]\n  [inst_3 : Nonempty S] [inst_4 : Nonempty I] [inst_5 : Nonempty Z] (t : ℝ) (A : Info.Channel I Y)\n  (B : Info.Channel S Z),\n  (∃ C, Info.Sim A C ∧ Info.worst t B C = Info.loss t A B) ∧\n    (∀ (C : Info.Channel S Z), Info.Sim A C → Info.loss t A B ≤ Info.worst t B C) ∧\n      ∃ q, ∀ (r : Info.Rule I Y S Z), Info.loss t A B ≤ ∑ j, q.p j * Info.test t B (Info.play A r) j",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C1",
    "title": "Comparison of experiments",
    "zh": "实验的比较",
    "page": 11,
    "file": "sections/substitution.tex",
    "start": 424,
    "end": 431,
    "label": "cor:experiment",
    "note": "固定状态且仅输出后处理。最小误差、奖励最大值和零误差判据。",
    "decls": [
      {
        "name": "Info.Bayes.mix",
        "module": "Information.Experiment",
        "type": "@Info.Bayes.mix : ∀ {S Y Z : Type} [inst : Fintype S] [inst : Fintype Y] [inst_1 : Fintype Z] [inst_2 : Nonempty S]\n  [inst_3 : Nonempty Z] (A : Info.Channel S Y) (C : Info.Channel S Z),\n  Info.Tables.Supplies Set.univ A C ↔ ∃ w, ∀ (s : S) (z : Z), (C s).p z = (Info.combine w (Info.groupOut A) s).p z",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Bayes.game",
        "module": "Information.Experiment",
        "type": "@Info.Bayes.game : ∀ {S Y Z : Type} [inst : Fintype S] [inst_1 : Fintype Y] [inst_2 : Fintype Z] [inst_3 : Nonempty S]\n  [inst_4 : Nonempty Z] (A : Info.Channel S Y) (B : Info.Channel S Z),\n  IsLeast {v | ∃ C, Info.Tables.Supplies Set.univ A C ∧ v = Info.worst 1 B C} (Info.Bayes.error A B) ∧\n    ∃ D, Info.Bayes.error A B ≤ Info.Bayes.value B D.matrix - Info.Bayes.value A D.matrix",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Bayes.comparison",
        "module": "Information.Experiment",
        "type": "@Info.Bayes.comparison : ∀ {S Y Z : Type} [inst : Fintype S] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  [inst_3 : Nonempty S] [inst_4 : Nonempty Z] (A : Info.Channel S Y) (B : Info.Channel S Z),\n  IsLeast {v | ∃ C, Info.Tables.Supplies Set.univ A C ∧ v = Info.peak fun s => Info.TV (B s) (C s)}\n      (Info.Bayes.error A B) ∧\n    (∀ (U : Type) [inst_5 : Fintype U] [inst_6 : Nonempty U] (D : Info.Task S U),\n        Info.Bayes.value B D.matrix - Info.Bayes.value A D.matrix ≤ Info.Bayes.error A B) ∧\n      (∃ D, Info.Bayes.value B D.matrix - Info.Bayes.value A D.matrix = Info.Bayes.error A B) ∧\n        ((∀ (U : Type) [inst_5 : Fintype U] [inst_6 : Nonempty U] (D : Info.Task S U),\n            Info.Bayes.value B D.matrix ≤ Info.Bayes.value A D.matrix) ↔\n          Info.Tables.Supplies Set.univ A B)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Bayes.achieves",
        "module": "Information.Experiment",
        "type": "@Info.Bayes.achieves : ∀ {S Y U : Type} [inst : Fintype S] [inst_1 : Fintype Y] [inst_2 : Fintype U]\n  [inst_3 : Nonempty S] [inst_4 : Nonempty U] (A : Info.Channel S Y) (C : Info.Channel S U),\n  Info.Tables.Supplies Set.univ A C → ∀ (F : S → U → ℝ), Info.dot F C ≤ Info.Bayes.value A F",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L2",
    "title": "A symmetric target",
    "zh": "对称目标",
    "page": 12,
    "file": "sections/substitution.tex",
    "start": 461,
    "end": 469,
    "label": "lem:orbit",
    "note": "实际编码译码吸收群置换。正支撑轨道上的概率成比例，未要求资源有对称性。",
    "decls": [
      {
        "name": "Info.Symmetry.orbit_overlap",
        "module": "Information.Orbit",
        "type": "@Info.Symmetry.orbit_overlap : ∀ {I Y S Z G : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype S]\n  [inst_3 : Fintype Z] [inst_4 : Group G] [inst_5 : Fintype G] {B : Info.Channel S Z},\n  Info.Symmetry B G →\n    ∀ [inst_6 : Nonempty S] [inst_7 : Nonempty I] [inst_8 : Nonempty Z] (A : Info.Channel I Y) (t : ℝ),\n      0 < t → Info.overlap t A B = min 1 (t * Info.H A (Info.Symmetry.supportReward B))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Symmetry.ratio",
        "module": "Information.Orbit",
        "type": "@Info.Symmetry.ratio : ∀ {S Z G : Type} [inst : Fintype S] [inst_1 : Fintype Z] [inst_2 : Group G] [inst_3 : Fintype G]\n  {B : Info.Channel S Z} (σ : Info.Symmetry B G) [inst_4 : Nonempty S] (C : Info.Channel S Z) (s : S) (z : Z),\n  0 < (B s).p z → (σ.sym C s).p z = Info.dot (Info.Symmetry.supportReward B) C * (B s).p z",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Symmetry.sim_sym",
        "module": "Information.Orbit",
        "type": "@Info.Symmetry.sim_sym : ∀ {S Z G : Type} [inst : Fintype S] [inst : Fintype Z] [inst_1 : Group G] [inst_2 : Fintype G]\n  {B : Info.Channel S Z} (σ : Info.Symmetry B G) (C : Info.Channel S Z), Info.Sim C (σ.sym C)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "D3",
    "title": "Incremental guessing cost",
    "zh": "猜测成本的增量",
    "page": 14,
    "file": "sections/measurement.tex",
    "start": 69,
    "end": 85,
    "label": "def:guessincrement",
    "note": "在正支撑上排序。独立辅助固定后才按不同观测排序。先平均矩再取对数。",
    "decls": [
      {
        "name": "Info.Rank.C",
        "module": "Information.RankCost",
        "type": "@Info.Rank.C : {J : Type} → [inst : Fintype J] → Info.Rank.Law J → ℝ → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.condCost",
        "module": "Information.RankCost",
        "type": "@Info.Rank.condCost : {Y : Type} →\n  [inst : Fintype Y] →\n    {F : Y → Type} → [inst_1 : (y : Y) → Fintype (F y)] → Info.Rank.Law Y → ((y : Y) → Info.Rank.Law (F y)) → ℝ → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.increment",
        "module": "Information.RankCost",
        "type": "@Info.Rank.increment : {J Y : Type} →\n  [inst : Fintype J] →\n    [inst_1 : Fintype Y] →\n      {F : Y → Type} →\n        [inst_2 : (y : Y) → Fintype (F y)] → Info.Rank.Law Y → ((y : Y) → Info.Rank.Law (F y)) → Info.Rank.Law J → ℝ → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.increments",
        "module": "Information.RankCost",
        "type": "@Info.Rank.increments : {Y : Type} →\n  [inst : Fintype Y] →\n    {F : Y → Type} → [inst_1 : (y : Y) → Fintype (F y)] → Info.Rank.Law Y → ((y : Y) → Info.Rank.Law (F y)) → ℝ → Set ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.U",
        "module": "Information.RankCost",
        "type": "@Info.Rank.U : {Y : Type} →\n  [inst : Fintype Y] →\n    {F : Y → Type} → [inst_1 : (y : Y) → Fintype (F y)] → Info.Rank.Law Y → ((y : Y) → Info.Rank.Law (F y)) → ℝ → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.restrictLaw",
        "module": "Information.RankAtoms",
        "type": "@Info.Rank.restrictLaw : {Ω : Type} → [inst : Fintype Ω] → (p : Info.Law Ω) → Info.Rank.Law { u // 0 < p.p u }",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.disintegrate",
        "module": "Information.RankLaw",
        "type": "@Info.Rank.disintegrate : ∀ {Ω A Y : Type} [inst : Fintype Ω] (p : Info.Rank.Law Ω) (X : Ω → A) (W : Ω → Y)\n  (f : (y : Info.Rank.Values W) → Info.Rank.Row X W y → ℝ),\n  (p.mean fun u => f (Info.Rank.tag X W u).fst (Info.Rank.tag X W u).snd) =\n    (Info.Rank.obs p X W).mean fun y => (Info.Rank.post p X W y).mean (f y)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P2",
    "title": "The cost of extending a search",
    "zh": "扩展搜索的成本",
    "page": 14,
    "file": "sections/measurement.tex",
    "start": 111,
    "end": 127,
    "label": "prop:insertion",
    "note": "任意非负权与正时间。列表位置区分重复项，极小值取得，保留单项和任意扩展。",
    "decls": [
      {
        "name": "Info.Agg.C_min",
        "module": "Information.AggInsert",
        "type": "Info.Agg.C_min : ∀ (A : Info.Agg.Jobs), IsLeast {c | ∃ B, List.Perm B A ∧ Info.Agg.completion 0 B = c} (Info.Agg.C A)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.insertion",
        "module": "Information.AggInsert",
        "type": "Info.Agg.insertion : ∀ (A : Info.Agg.Jobs) (s : ℝ) (hs : 0 ≤ s),\n  Info.Agg.C (A ++ [Info.Agg.unitJob s hs]) - Info.Agg.C A - s = Info.Agg.curve A s",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.curve_min",
        "module": "Information.AggInsert",
        "type": "Info.Agg.curve_min : ∀ (A : Info.Agg.Jobs) (s : ℝ), IsLeast (Set.range (Info.Agg.choiceCost A s)) (Info.Agg.curve A s)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.C_extension",
        "module": "Information.AggInsert",
        "type": "Info.Agg.C_extension : ∀ (A B : Info.Agg.Jobs),\n  Info.Agg.C (A ++ B) - Info.Agg.C A - Info.Agg.C B =\n    (List.map (fun y => y.time * Info.Agg.curve A (Info.Agg.odds y)) B).sum",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T2",
    "title": "Scalar aggregation",
    "zh": "标量聚合",
    "page": 16,
    "file": "sections/measurement.tex",
    "start": 251,
    "end": 258,
    "label": "thm:aggregation",
    "note": "b 非零且可正可负。分别核查公理 A B 与非零 a 下的保序替代版。",
    "decls": [
      {
        "name": "Info.Agg.scalar",
        "module": "Information.AggScalar",
        "type": "@Info.Agg.scalar : ∀ {F : Info.Agg.Score},\n  F [Info.Agg.unit] = 0 → Info.Agg.b F ≠ 0 → (Info.Agg.AxA F ∧ Info.Agg.AxB F ↔ Info.Agg.Powers F)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.scalar_order",
        "module": "Information.AggScalar",
        "type": "@Info.Agg.scalar_order : ∀ {F : Info.Agg.Score},\n  F [Info.Agg.unit] = 0 →\n    Info.Agg.b F ≠ 0 → Info.Agg.a F ≠ 0 → (Info.Agg.ScaleLaw F ∧ Info.Agg.Preserves F ↔ Info.Agg.Powers F)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P3",
    "title": "Two-cost aggregation",
    "zh": "双成本聚合",
    "page": 17,
    "file": "sections/measurement.tex",
    "start": 327,
    "end": 335,
    "label": "thm:twocosts",
    "note": "正二元列表，局部单侧上界，阶数存在唯一、两种乘幂写法及交换等式。",
    "decls": [
      {
        "name": "Info.Agg.twoCosts",
        "module": "Information.Agg",
        "type": "@Info.Agg.twoCosts : ∀ {J : List Info.Agg.Pair → ℝ},\n  Info.Agg.Admissible J ↔ ∃! p, ∀ (A : List Info.Agg.Pair), A ≠ [] → J A = Info.Agg.Z p A",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.term_ratio",
        "module": "Information.Agg",
        "type": "Info.Agg.term_ratio : ∀ (p : ℝ) (x : Info.Agg.Pair), Info.Agg.term p x = ↑x.2 * (↑x.1 / ↑x.2) ^ p",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.Z_order",
        "module": "Information.Agg",
        "type": "Info.Agg.Z_order : ∀ (p : ℝ), Info.Agg.order (Info.Agg.Z p) = p",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.Z_exchange",
        "module": "Information.Agg",
        "type": "Info.Agg.Z_exchange : ∀ (p : ℝ) (A : List Info.Agg.Pair), Info.Agg.Z p A = Info.Agg.Z (1 - p) (List.map Prod.swap A)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L3",
    "title": "Finite harmonic bound",
    "zh": "有限调和数界",
    "page": 19,
    "file": "sections/measurement.tex",
    "start": 515,
    "end": 532,
    "label": "lem:harmonic",
    "note": "逐阶 r>-1，零阶单列。含 N=1 等号必要充分和 M,N>1 的严格性。",
    "decls": [
      {
        "name": "Info.Rank.harmonic_rank",
        "module": "Information.RankSingle",
        "type": "@Info.Rank.harmonic_rank : ∀ {Y : Type} [inst : Fintype Y] {r : ℝ} {d : ℕ} {F : Y → Type}\n  [inst_1 : (y : Y) → Fintype (F y)] (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)),\n  -1 < r →\n    (∀ (y : Y), Fintype.card (F y) ≤ d) →\n      0 ≤ Info.Rank.arimoto P A r - Info.Rank.condCost P A r ∧\n        Info.Rank.arimoto P A r - Info.Rank.condCost P A r ≤ Real.logb 2 (Info.Rank.h d)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.harmonic_aux",
        "module": "Information.RankHarmonic",
        "type": "@Info.Rank.harmonic_aux : ∀ {Y : Type} [inst : Fintype Y] {r : ℝ} {N d : ℕ} {F : Y → Type}\n  [inst_1 : (y : Y) → Fintype (F y)] (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)) (hn : 0 < N),\n  -1 < r →\n    (∀ (y : Y), Fintype.card (F y) ≤ d) →\n      0 ≤ Info.Rank.arimoto P A r - Info.Rank.increment P A (Info.Rank.z hn r) r ∧\n        Info.Rank.arimoto P A r - Info.Rank.increment P A (Info.Rank.z hn r) r ≤\n          Real.logb 2 (Info.Rank.h (d * N) / Info.Rank.h N)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.harmonic_equality",
        "module": "Information.RankEqualityLaw",
        "type": "@Info.Rank.harmonic_equality : ∀ {Y : Type} [inst : Fintype Y] {r : ℝ} {d : ℕ} {F : Y → Type}\n  [inst_1 : (y : Y) → Fintype (F y)] (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)),\n  -1 < r →\n    (∀ (y : Y), Fintype.card (F y) ≤ d) →\n      (Info.Rank.arimoto P A r - Info.Rank.condCost P A r = Real.logb 2 (Info.Rank.h d) ↔\n        ∀ (y : Y), Fintype.card (F y) = d ∧ Info.Rank.powerLaw (A y) r)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.harmonic_strict",
        "module": "Information.RankPenultimate",
        "type": "@Info.Rank.harmonic_strict : ∀ {Y : Type} [inst : Fintype Y] {r : ℝ} {N d : ℕ} {F : Y → Type}\n  [inst_1 : (y : Y) → Fintype (F y)] (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)) (hn : 1 < N),\n  -1 < r →\n    (∀ (y : Y), Fintype.card (F y) ≤ d) →\n      1 < d →\n        Info.Rank.arimoto P A r - Info.Rank.increment P A (Info.Rank.z (Nat.zero_lt_of_lt hn) r) r <\n          Real.logb 2 (Info.Rank.h (d * N) / Info.Rank.h N)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T3",
    "title": "The cost of an independent task",
    "zh": "独立任务的代价",
    "page": 20,
    "file": "sections/measurement.tex",
    "start": 536,
    "end": 550,
    "label": "thm:increment",
    "note": "含 −1 切换、有限截断、单点集和半开值域。后验族取实际 obs 和 post。若 M>1 取实现最大支撑的行。",
    "decls": [
      {
        "name": "Info.Rank.all_order_sup",
        "module": "Information.RankAll",
        "type": "@Info.Rank.all_order_sup : ∀ {Y : Type} [inst : Fintype Y] {F : Y → Type} [inst_1 : (y : Y) → Fintype (F y)]\n  (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)) (r : ℝ),\n  Info.Rank.U P A r = if -1 < r then Info.Rank.arimoto P A r else Info.Rank.minEntropy P A / |r|",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.extremizer_formula",
        "module": "Information.RankAll",
        "type": "@Info.Rank.extremizer_formula : ∀ {N : ℕ} (hn : 0 < N) (r : ℝ) (j : Fin N),\n  (Info.Rank.extremizer hn r).mass j = Info.Rank.idx j ^ (-max (1 + r) 0) / ∑ k, Info.Rank.idx k ^ (-max (1 + r) 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.all_order_bound",
        "module": "Information.RankAll",
        "type": "@Info.Rank.all_order_bound : ∀ {Y : Type} [inst : Fintype Y] {N d : ℕ} {F : Y → Type} [inst_1 : (y : Y) → Fintype (F y)]\n  (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)) (hn : 0 < N) (r : ℝ),\n  (∀ (y : Y), Fintype.card (F y) ≤ d) →\n    0 ≤ Info.Rank.target P A r - Info.Rank.increment P A (Info.Rank.extremizer hn r) r ∧\n      Info.Rank.target P A r - Info.Rank.increment P A (Info.Rank.extremizer hn r) r ≤\n        Real.logb 2 (Info.Rank.h (d * N) / Info.Rank.h N)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.all_order_lim",
        "module": "Information.RankAll",
        "type": "@Info.Rank.all_order_lim : ∀ {Y : Type} [inst : Fintype Y] {F : Y → Type} [inst_1 : (y : Y) → Fintype (F y)]\n  (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)) (r : ℝ),\n  Filter.Tendsto (fun n => Info.Rank.increment P A (Info.Rank.extremizer (Nat.succ_pos n) r) r) Filter.atTop\n    (nhds (Info.Rank.target P A r))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.increments_zero",
        "module": "Information.RankMinimum",
        "type": "@Info.Rank.increments_zero : ∀ {Y : Type} [inst : Fintype Y] {F : Y → Type} [inst_1 : (y : Y) → Fintype (F y)]\n  (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)) (r : ℝ),\n  (∀ (y : Y), Fintype.card (F y) ≤ 1) → Info.Rank.increments P A r = {0}",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.increments_range",
        "module": "Information.RankRange",
        "type": "@Info.Rank.increments_range : ∀ {Y : Type} [inst : Fintype Y] {F : Y → Type} [inst_1 : (y : Y) → Fintype (F y)]\n  (P : Info.Rank.Law Y) (A : (y : Y) → Info.Rank.Law (F y)) (r : ℝ) (y : Y),\n  1 < Fintype.card (F y) → Info.Rank.increments P A r = Set.Ico (Info.Rank.condCost P A r) (Info.Rank.U P A r)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T4",
    "title": "Information density from paired ranks",
    "zh": "从配对名次得到信息密度",
    "page": 21,
    "file": "sections/measurement.tex",
    "start": 649,
    "end": 661,
    "label": "thm:density",
    "note": "同一辅助标签。有限界用自然对数 ln d，保存量和信息密度用底二。对所有并列处理及实数 r≥1。",
    "decls": [
      {
        "name": "Info.Rank.paired_ranks",
        "module": "Information.RankDensity",
        "type": "@Info.Rank.paired_ranks : ∀ {Ω A Y Z : Type} [inst : Fintype Ω] {N d : ℕ} {p : Info.Rank.Law Ω} {X : Ω → A} {W : Ω → Y}\n  (hn : 0 < N) (s : Info.Rank.Orders p X W N) {V : Ω → Z} (t : Info.Rank.Orders p X V N),\n  Fintype.card (Info.Rank.Values X) ≤ d →\n    ((p.pair (Info.Rank.aux hn)).mean fun a => 2 ^ |Info.Rank.err s t a| - 1) ≤\n        2 * (2 ^ Real.logb 2 (Info.Rank.h (d * N) / Info.Rank.h N) - 1) ∧\n      2 * (2 ^ Real.logb 2 (Info.Rank.h (d * N) / Info.Rank.h N) - 1) ≤ 2 * Real.log ↑d / Info.Rank.h N",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.paired_Lr",
        "module": "Information.RankDensity",
        "type": "@Info.Rank.paired_Lr : ∀ {Ω A B Y Z : Type} [inst : Fintype Ω] {p : Info.Rank.Law Ω} {X : Ω → A} {W : Ω → Y} {U : Ω → B}\n  {V : Ω → Z} (s : (n : ℕ) → Info.Rank.Orders p X W (n + 1)) (t : (n : ℕ) → Info.Rank.Orders p U V (n + 1)) {r : ℝ},\n  1 ≤ r →\n    Filter.Tendsto (fun n => (p.pair (Info.Rank.aux (Nat.succ_pos n))).mean fun a => |Info.Rank.err (s n) (t n) a| ^ r)\n      Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.orders",
        "module": "Information.RankDensity",
        "type": "@Info.Rank.orders : {Ω A Y : Type} →\n  [inst : Fintype Ω] → (p : Info.Rank.Law Ω) → (X : Ω → A) → (W : Ω → Y) → (N : ℕ) → Info.Rank.Orders p X W N",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.err_eq",
        "module": "Information.RankDensity",
        "type": "@Info.Rank.err_eq : ∀ {Ω A B Y Z : Type} [inst : Fintype Ω] {N : ℕ} {p : Info.Rank.Law Ω} {X : Ω → A} {W : Ω → Y}\n  {U : Ω → B} {V : Ω → Z} (s : Info.Rank.Orders p X W N) (t : Info.Rank.Orders p U V N) (a : Ω × Fin N),\n  Info.Rank.err s t a = Info.Rank.D t a - Info.Rank.D s a",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C2",
    "title": "Joint guessing and the chain rule",
    "zh": "联合猜测与链式法则",
    "page": 22,
    "file": "sections/measurement.tex",
    "start": 692,
    "end": 711,
    "label": "cor:guesschain",
    "note": "同一辅助和空前缀，末项条件支撑上界。元组以列表保存。",
    "decls": [
      {
        "name": "Info.Rank.chain_L1",
        "module": "Information.RankChain",
        "type": "@Info.Rank.chain_L1 : ∀ {Ω A Y : Type} [inst : Fintype Ω] {p : Info.Rank.Law Ω} {x : ℕ → Ω → A} {W : Ω → Y}\n  (s : (i n : ℕ) → Info.Rank.Orders p (Info.Rank.pref x i) W (n + 1)) (i : ℕ),\n  Filter.Tendsto\n    (fun n =>\n      (p.pair (Info.Rank.aux (Nat.succ_pos n))).mean fun a =>\n        |Real.logb 2 (Info.Rank.R (s (i + 1) n) a / Info.Rank.R (s i n) a) -\n            -Real.logb 2 (Info.Rank.prob p (x i) (Info.Rank.past x W i) a.1)|)\n    Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.chain_entropy",
        "module": "Information.RankChain",
        "type": "@Info.Rank.chain_entropy : ∀ {Ω A Y : Type} [inst : Fintype Ω] (p : Info.Rank.Law Ω) (x : ℕ → Ω → A) (W : Ω → Y)\n  (k : ℕ), Info.Rank.H p (Info.Rank.pref x k) W = ∑ i ∈ Finset.range k, Info.Rank.H p (x i) (Info.Rank.past x W i)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.chain_finite",
        "module": "Information.RankChain",
        "type": "@Info.Rank.chain_finite : ∀ {Ω A Y : Type} [inst : Fintype Ω] {N d k : ℕ} {p : Info.Rank.Law Ω} {x : ℕ → Ω → A}\n  {W : Ω → Y} (hn : 0 < N) (s : (i : ℕ) → Info.Rank.Orders p (Info.Rank.pref x i) W N),\n  Info.Rank.SupportLe (Info.Rank.pref x k) W d →\n    let gap :=\n      Info.Rank.H p (Info.Rank.pref x k) W -\n        ∑ i ∈ Finset.range k,\n          (p.pair (Info.Rank.aux hn)).mean fun u => Real.logb 2 (Info.Rank.R (s (i + 1)) u / Info.Rank.R (s i) u);\n    0 ≤ gap ∧ gap ≤ Real.logb 2 (Info.Rank.h (d * N) / Info.Rank.h N)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.telescope",
        "module": "Information.RankChain",
        "type": "@Info.Rank.telescope : ∀ {Ω A Y : Type} [inst : Fintype Ω] {N : ℕ} {p : Info.Rank.Law Ω} {x : ℕ → Ω → A} {W : Ω → Y}\n  (hn : 0 < N) (s : (i : ℕ) → Info.Rank.Orders p (Info.Rank.pref x i) W N) (k : ℕ),\n  (∑ i ∈ Finset.range k,\n      (p.pair (Info.Rank.aux hn)).mean fun u => Real.logb 2 (Info.Rank.R (s (i + 1)) u / Info.Rank.R (s i) u)) =\n    (p.pair (Info.Rank.aux hn)).mean fun u => Real.logb 2 (Info.Rank.R (s k) u / Info.Rank.idx u.2)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.R_zero",
        "module": "Information.RankLog",
        "type": "@Info.Rank.R_zero : ∀ {Ω A Y : Type} [inst : Fintype Ω] {N : ℕ} {p : Info.Rank.Law Ω} {W : Ω → Y} {a : A}\n  (s : Info.Rank.Orders p (fun x => a) W N) (u : Ω × Fin N), Info.Rank.R s u = Info.Rank.idx u.2",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C3",
    "title": "Recovery of a finite experiment",
    "zh": "有限实验的恢复",
    "page": 24,
    "file": "sections/measurement.tex",
    "start": 898,
    "end": 902,
    "label": "cor:recover-experiment",
    "note": "满支撑先验，按输出律后处理，包含零列。",
    "decls": [
      {
        "name": "Info.Rank.experiment_recovery",
        "module": "Information.RankExperiment",
        "type": "@Info.Rank.experiment_recovery : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  (p : Info.Rank.Law X) (K : Info.Channel X Y) (W : Info.Channel X Z),\n  Info.Tables.Equivalent Set.univ K W ↔ Info.Rank.posteriorLaw p K = Info.Rank.posteriorLaw p W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.supplies_of_same",
        "module": "Information.RankExperiment",
        "type": "@Info.Rank.supplies_of_same : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  (p : Info.Rank.Law X) (K : Info.Channel X Y) (W : Info.Channel X Z),\n  Info.Rank.posteriorLaw p K = Info.Rank.posteriorLaw p W → Info.Tables.Supplies Set.univ K W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T5",
    "title": "Binary guessing at one order",
    "zh": "固定一个阶的二元猜测",
    "page": 25,
    "file": "sections/measurement.tex",
    "start": 920,
    "end": 932,
    "label": "thm:binary-recovery",
    "note": "有限阶允许非空开集及文中立方体，保留共同背景和满支撑先验。无限阶单独从一猜恢复。",
    "decls": [
      {
        "name": "Info.Rank.binary_open",
        "module": "Information.RankFinite",
        "type": "@Info.Rank.binary_open : ∀ {X Y Z U : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  [inst_3 : Fintype U] (p : Info.Rank.Law X) (K : Info.Channel X Y) (W : Info.Channel X Z) (B : Info.Channel X U)\n  {q : ℝ},\n  0 < q →\n    ∀ {O : Set (X → ℝ)},\n      Info.Rank.openMarks O →\n        (Info.Tables.Equivalent Set.univ K W ↔ ∀ a ∈ O, Info.Rank.gainFinite p K B q a = Info.Rank.gainFinite p W B q a)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.binary_finite",
        "module": "Information.RankFinite",
        "type": "@Info.Rank.binary_finite : ∀ {X Y Z U : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  [inst_3 : Fintype U] (p : Info.Rank.Law X) (K : Info.Channel X Y) (W : Info.Channel X Z) (B : Info.Channel X U)\n  {q η : ℝ},\n  0 < q →\n    0 < η →\n      η < 1 / 2 →\n        (Info.Tables.Equivalent Set.univ K W ↔\n          ∀ (a : X → ℝ), Info.Rank.cube η a → Info.Rank.gainFinite p K B q a = Info.Rank.gainFinite p W B q a)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.binary_inf",
        "module": "Information.RankBinary",
        "type": "@Info.Rank.binary_inf : ∀ {X Y Z U : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  [inst_3 : Fintype U] (p : Info.Rank.Law X) (K : Info.Channel X Y) (W : Info.Channel X Z) (B : Info.Channel X U)\n  {η : ℝ},\n  0 < η →\n    (Info.Tables.Equivalent Set.univ K W ↔\n      ∀ (a : X → ℝ), Info.Rank.cube η a → Info.Rank.gainInf p K B a = Info.Rank.gainInf p W B a)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.binarySuccess_eq",
        "module": "Information.RankBinary",
        "type": "@Info.Rank.binarySuccess_eq : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (p : Info.Rank.Law X)\n  (K : Info.Channel X Y) (a : X → ℝ),\n  Info.Rank.binarySuccess p K a = ∑ y, max (∑ i, p.mass i * (K i).p y * a i) (∑ i, p.mass i * (K i).p y * (1 - a i))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.binary_finite_opt",
        "module": "Information.RankMark",
        "type": "@Info.Rank.binary_finite_opt : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (p : Info.Rank.Law X)\n  (K : Info.Channel X Y) {a : X → ℝ} (ha : ∀ (i : X), 0 < a i ∧ a i < 1) {q : ℝ},\n  0 < q →\n    Info.Rank.U (Info.Rank.restrictLaw (Info.Rank.output p K)) (Info.Rank.marks p K ha) (1 / q - 1) =\n      Info.Rank.binaryFinite p K q a",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P4",
    "title": "Scores attainable with one encoder",
    "zh": "同一编码器可达到的分数",
    "page": 26,
    "file": "sections/composition.tex",
    "start": 24,
    "end": 32,
    "label": "prop:simultaneous-values",
    "note": "任意问题各自答案字母表。一个模拟方案生成整张表，按题投影。证明允许任意实收益和分数。",
    "decls": [
      {
        "name": "Info.simultaneous",
        "module": "Information.Simultaneous",
        "type": "@Info.simultaneous : ∀ {I Y X J : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype X]\n  [inst_3 : Fintype J] [inst_4 : Nonempty I] [inst_5 : Nonempty J] {U : J → Type} [inst_6 : (j : J) → Fintype (U j)]\n  [inst_7 : ∀ (j : J), Nonempty (U j)] (W : Info.Channel I Y) (p : Info.Law X) (f : (j : J) → X → U j → ℝ) (s : J → ℝ),\n  (∃ C, Info.Sim W C ∧ ∀ (j : J), s j ≤ Info.dot (Info.component p f j) C) ↔\n    ∀ (q : Info.Law J), ∑ j, q.p j * s j ≤ Info.H W (Info.weighted p f q)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.component_score",
        "module": "Information.Simultaneous",
        "type": "@Info.component_score : ∀ {X J : Type} [inst : Fintype X] [inst_1 : Fintype J] [inst_2 : Nonempty J] {U : J → Type}\n  [inst_3 : (j : J) → Fintype (U j)] [inst_4 : ∀ (j : J), Nonempty (U j)] (p : Info.Law X) (f : (j : J) → X → U j → ℝ)\n  (j : J) (C : Info.Channel X ((j : J) → U j)),\n  Info.dot (fun x u => p.p x * f j x u) (Info.groupOut C fun a => a j) = Info.dot (Info.component p f j) C",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.weighted_dot",
        "module": "Information.Simultaneous",
        "type": "@Info.weighted_dot : ∀ {X J : Type} [inst : Fintype X] [inst_1 : Fintype J] [inst_2 : Nonempty J] {U : J → Type}\n  [inst_3 : (j : J) → Fintype (U j)] [inst_4 : ∀ (j : J), Nonempty (U j)] (p : Info.Law X) (f : (j : J) → X → U j → ℝ)\n  (q : Info.Law J) (C : Info.Channel X ((j : J) → U j)),\n  Info.dot (Info.weighted p f q) C = ∑ j, q.p j * Info.dot (Info.component p f j) C",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.sim_mix",
        "module": "Information.Loss",
        "type": "@Info.sim_mix : ∀ {I Y S Z : Type} [inst : Fintype I] [inst_1 : Fintype Y] [inst_2 : Fintype S] [inst_3 : Fintype Z]\n  (A : Info.Channel I Y) (B : Info.Channel S Z),\n  Info.Sim A B ↔ ∃ w, ∀ (s : S) (z : Z), (B s).p z = (Info.combine w (Info.play A) s).p z",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "D4",
    "title": "Common representation",
    "zh": "共同表征",
    "page": 27,
    "file": "sections/composition.tex",
    "start": 83,
    "end": 91,
    "label": "def:common",
    "note": "K 仅依赖状态，保留题目相关支持。",
    "decls": [
      {
        "name": "Info.Tables.Common",
        "module": "Information.Tables",
        "type": "@Info.Tables.Common : {X Z U : Type} →\n  [inst : Fintype U] →\n    {Y : Z → Type} → [inst_1 : (z : Z) → Fintype (Y z)] → (Z → Set X) → Info.Tables.Family X Y → Info.Channel X U → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.support",
        "module": "Information.Tables",
        "type": "@Info.Tables.support : {X Z : Type} → [inst : Fintype X] → [inst_1 : Fintype Z] → Info.Law (X × Z) → Z → Set X",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.Supplies",
        "module": "Information.Tables",
        "type": "@Info.Tables.Supplies : {X U V : Type} →\n  [inst : Fintype U] → [inst_1 : Fintype V] → Set X → Info.Channel X U → Info.Channel X V → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L4",
    "title": "Reduction to answer tables",
    "zh": "化归为答案表",
    "page": 27,
    "file": "sections/composition.tex",
    "start": 116,
    "end": 119,
    "label": "lem:table-reduction",
    "note": "独立抽各列，反向读列，检查生成核仅依赖表征。",
    "decls": [
      {
        "name": "Info.Tables.reduction",
        "module": "Information.Tables",
        "type": "@Info.Tables.reduction : ∀ {X Z U : Type} [inst : Fintype Z] [inst_1 : Fintype U] {Y : Z → Type}\n  [inst_2 : (z : Z) → Fintype (Y z)] {S : Z → Set X} {W : Info.Tables.Family X Y} {K : Info.Channel X U},\n  Info.Tables.Common S W K ↔ ∃ Q, Info.Tables.Feasible S W Q ∧ Info.Tables.Supplies Set.univ K Q",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.marginal",
        "module": "Information.Tables",
        "type": "@Info.Tables.marginal : ∀ {Z : Type} [inst : Fintype Z] {Y : Z → Type} [inst_1 : (z : Z) → Fintype (Y z)]\n  (q : (z : Z) → Info.Law (Y z)) (z : Z) (y : Y z), ((Info.Tables.independently q).map fun t => t z).p y = (q z).p y",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.independently",
        "module": "Information.Tables",
        "type": "@Info.Tables.independently : {Z : Type} →\n  [inst : Fintype Z] →\n    {Y : Z → Type} → [inst_1 : (z : Z) → Fintype (Y z)] → ((z : Z) → Info.Law (Y z)) → Info.Law (Info.Tables.Table Y)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "D5",
    "title": "Compatibility",
    "zh": "相容性",
    "page": 28,
    "file": "sections/composition.tex",
    "start": 152,
    "end": 159,
    "label": "def:compatibility",
    "note": "逐支持集存在双向随机核，表征空间可变。",
    "decls": [
      {
        "name": "Info.Tables.Compatible",
        "module": "Information.Tables",
        "type": "@Info.Tables.Compatible : {X Z U : Type} →\n  [inst : Fintype U] →\n    {Y : Z → Type} → [inst_1 : (z : Z) → Fintype (Y z)] → (Z → Set X) → Info.Tables.Family X Y → Info.Channel X U → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.Admits",
        "module": "Information.Tables",
        "type": "@Info.Tables.Admits : {X Z : Type} →\n  {Y : Z → Type} → [inst : (z : Z) → Fintype (Y z)] → (Z → Set X) → Info.Tables.Family X Y → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.Equivalent",
        "module": "Information.Tables",
        "type": "@Info.Tables.Equivalent : {X U V : Type} →\n  [inst : Fintype U] → [inst_1 : Fintype V] → Set X → Info.Channel X U → Info.Channel X V → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P5",
    "title": "Criteria for compatibility",
    "zh": "相容性判据",
    "page": 28,
    "file": "sections/composition.tex",
    "start": 181,
    "end": 210,
    "label": "prop:compatibility-criteria",
    "note": "四个条件与最小值判别。零质量事件和未用答案分别处理。",
    "decls": [
      {
        "name": "Info.Tables.criteria",
        "module": "Information.TablesCriteria",
        "type": "@Info.Tables.criteria : ∀ {X Z : Type} [inst : Fintype X] [inst_1 : Fintype Z] {Y : Z → Type}\n  [inst_2 : (z : Z) → Fintype (Y z)] {p : Info.Law (X × Z)} {W : Info.Tables.Family X Y}\n  {Q : Info.Channel X (Info.Tables.Table Y)},\n  Info.Tables.Feasible (Info.Tables.support p) W Q →\n    (Info.Tables.Compatible (Info.Tables.support p) W Q ↔ Info.Tables.Independent p W Q) ∧\n      (Info.Tables.Independent p W Q ↔ Info.Tables.tableScore p Q = Info.Tables.answerScore p W) ∧\n        (Info.Tables.tableScore p Q = Info.Tables.answerScore p W ↔ Info.Tables.Coefficients p W Q)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.minimum",
        "module": "Information.TablesCompact",
        "type": "@Info.Tables.minimum : ∀ {X Z : Type} [inst : Fintype X] [inst_1 : Fintype Z] {Y : Z → Type}\n  [inst_2 : (z : Z) → Fintype (Y z)] (p : Info.Law (X × Z)) (W : Info.Tables.Family X Y), ∃ Q, Info.Tables.Attains p W Q",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.family_criterion",
        "module": "Information.TablesCriteria",
        "type": "@Info.Tables.family_criterion : ∀ {X Z : Type} [inst : Fintype X] [inst_1 : Fintype Z] {Y : Z → Type}\n  [inst_2 : (z : Z) → Fintype (Y z)] {p : Info.Law (X × Z)} {W : Info.Tables.Family X Y},\n  Info.Tables.Admits (Info.Tables.support p) W ↔\n    IsLeast {r | ∃ Q, Info.Tables.Feasible (Info.Tables.support p) W Q ∧ Info.Tables.tableScore p Q = r}\n      (Info.Tables.answerScore p W)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.optimal_compatible",
        "module": "Information.TablesCriteria",
        "type": "@Info.Tables.optimal_compatible : ∀ {X Z : Type} [inst : Fintype X] [inst_1 : Fintype Z] {Y : Z → Type}\n  [inst_2 : (z : Z) → Fintype (Y z)] {p : Info.Law (X × Z)} {W : Info.Tables.Family X Y}\n  {Q : Info.Channel X (Info.Tables.Table Y)},\n  Info.Tables.Admits (Info.Tables.support p) W →\n    Info.Tables.Attains p W Q →\n      Info.Tables.Compatible (Info.Tables.support p) W Q ∧ Info.Tables.Least (Info.Tables.support p) W Q",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T6",
    "title": "Local and global compatibility",
    "zh": "局部与整体相容性",
    "page": 29,
    "file": "sections/composition.tex",
    "start": 272,
    "end": 282,
    "label": "thm:tree",
    "note": "任意有限实验的双向条件。逐状态连通与删边条件等价。反例保留同一严格正有理向量、任意接近均匀、行互异。",
    "decls": [
      {
        "name": "Info.Tables.exact_obstruction",
        "module": "Information.Faces",
        "type": "@Info.Tables.exact_obstruction : ∀ {X Z : Type} {S : Z → Set X} [inst : Fintype X] [inst : Fintype Z]\n  [inst : Nonempty Z],\n  (¬∃ E, Info.Tables.Join S E Set.univ) →\n    (∃ C, Info.Tables.Polygon S C) ∨ ∃ C, 3 ≤ C.ncard ∧ (∀ (i : Z), ¬C ⊆ S i) ∧ ∀ x ∈ C, ∃ i, C ∩ S i = C \\ {x}",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.local_global",
        "module": "Information.TablesConverse",
        "type": "@Info.Tables.local_global : ∀ {X Z : Type} [inst : Fintype X] {S : Z → Set X} [inst : Fintype Z] [inst : Nonempty Z],\n  (∀ (Y : Z → Type) (x : (z : Z) → Fintype (Y z)) (W : Info.Tables.Family X Y),\n      (∀ (i j : Z), Info.Tables.Equivalent (S i ∩ S j) (W i) (W j)) → Info.Tables.Admits S W) ↔\n    ∃ E, Info.Tables.Join S E Set.univ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.join_compatibility",
        "module": "Information.TablesJoin",
        "type": "@Info.Tables.join_compatibility : ∀ {X Z : Type} {E : Z → Z → Prop} {S : Z → Set X} [inst : Fintype X]\n  [inst : Fintype Z] {Y : Z → Type} [inst : (z : Z) → Fintype (Y z)] {W : Info.Tables.Family X Y},\n  Info.Tables.Join S E Set.univ → (Info.Tables.Admits S W ↔ Info.Tables.EdgeTests S W E)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.join_iff_cuts",
        "module": "Information.TablesCut",
        "type": "@Info.Tables.join_iff_cuts : ∀ {X Z : Type} {E : Z → Z → Prop} {L : Set Z} {S : Z → Set X},\n  Info.Tables.Tree E L →\n    (Info.Tables.Join S E L ↔\n      ∀ i ∈ L,\n        ∀ j ∈ L,\n          E i j →\n            ∀ (P : Set Z),\n              Info.Tables.Cut E L P i j → Info.Tables.cover S (L ∩ P) ∩ Info.Tables.cover S (L ∩ Pᶜ) = S i ∩ S j)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Tables.no_tree",
        "module": "Information.TablesConverse",
        "type": "@Info.Tables.no_tree : ∀ {X Z : Type} [inst : Fintype X] {S : Z → Set X} [inst : Fintype Z] [inst : Nonempty Z],\n  (¬∃ E, Info.Tables.Join S E Set.univ) →\n    ∃ U x,\n      ∀ (ε : ℝ),\n        0 < ε →\n          ∃ q W,\n            (∀ (u : U), 0 < q.p u ∧ (∃ a, q.p u = ↑a) ∧ |q.p u - 1 / ↑(Fintype.card U)| < ε) ∧\n              (∀ (i : Z) (x_1 : X), ∃ e, ∀ (u : (fun x => U) i), (W i x_1).p u = q.p (e u)) ∧\n                (∀ (i : Z), Function.Injective fun x_1 => (W i x_1).p) ∧\n                  (∀ (i j : Z), Info.Tables.Equivalent (S i ∩ S j) (W i) (W j)) ∧ ¬Info.Tables.Admits S W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "D6",
    "title": "Increment in decision value",
    "zh": "决策价值的增量",
    "page": 30,
    "file": "sections/composition.tex",
    "start": 328,
    "end": 334,
    "label": "def:decision-increment",
    "note": "固定状态实验与一般信道分开，每一矩阵在同一背景下取差。",
    "decls": [
      {
        "name": "Info.Profile.increment",
        "module": "Information.Profiles",
        "type": "@Info.Profile.increment : {C T : Type 1} → (C → T → ℝ) → C → C → T → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Profile.chain",
        "module": "Information.Profiles",
        "type": "@Info.Profile.chain : ∀ {C T : Type 1} (V : C → T → ℝ) (A P J : C) (F : T),\n  Info.Profile.increment V A J F = Info.Profile.increment V A P F + Info.Profile.increment V P J F",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Profile.cancel",
        "module": "Information.Profiles",
        "type": "@Info.Profile.cancel : ∀ {C T : Type 1} (V : C → T → ℝ) (A P J : C) (F : T),\n  Info.Profile.increment V A J F - Info.Profile.increment V A P F = V J F - V P F",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.eval",
        "module": "Information.Profiles",
        "type": "Info.Scale.eval : Info.Scale.Chan → Info.Scale.Test → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Bayes.eval",
        "module": "Information.Profiles",
        "type": "@Info.Bayes.eval : {S : Type} → [inst : Fintype S] → Info.Bayes.Exp S → Info.MatrixTest S → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "D7",
    "title": "Sufficient supplements and realization radius",
    "zh": "充分补充与实现半径",
    "page": 31,
    "file": "sections/composition.tex",
    "start": 379,
    "end": 390,
    "label": "def:supplement-profiles",
    "note": "同一个补充对所有任务有效，半径为下确界。信道用联合编解码，实验在相同状态上独立。",
    "decls": [
      {
        "name": "Info.Profile.sufficient",
        "module": "Information.Profiles",
        "type": "@Info.Profile.sufficient : {C T : Type 1} → (C → T → ℝ) → (C → C → C) → C → C → Set C",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Profile.discrepancy",
        "module": "Information.Profiles",
        "type": "@Info.Profile.discrepancy : {C T : Type 1} → (C → T → ℝ) → C → C → C → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Profile.radius",
        "module": "Information.Profiles",
        "type": "@Info.Profile.radius : {C T : Type 1} → (C → T → ℝ) → (C → C → C) → C → C → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Profile.radius_eq",
        "module": "Information.Profiles",
        "type": "@Info.Profile.radius_eq : ∀ {C T : Type 1} {V : C → T → ℝ} (join : C → C → C) {e : C → C → ℝ},\n  Info.Profile.Exact V e →\n    ∀ (A J : C), Info.Profile.radius V join A J = sInf (Set.range fun D => max (e (join A D) J) (e J (join A D)))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.exact_gain",
        "module": "Information.Profiles",
        "type": "Info.Scale.exact_gain : Info.Profile.Exact Info.Scale.eval Info.Scale.err",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Bayes.exact_gain",
        "module": "Information.Profiles",
        "type": "@Info.Bayes.exact_gain : ∀ {S : Type} [inst : Fintype S] [inst_1 : Nonempty S],\n  Info.Profile.Exact Info.Bayes.eval Info.Bayes.err",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.supplements_eq",
        "module": "Information.Profiles",
        "type": "Info.Scale.supplements_eq : ∀ (A B : Info.Scale.Chan), Info.Scale.supplements A B = {D | B ≤ Info.Scale.times A D}",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "E1",
    "title": "The triangle",
    "zh": "三角形",
    "page": 31,
    "file": "sections/composition.tex",
    "start": 400,
    "end": 447,
    "label": "ex:triangle",
    "note": "三条边重叠、两个任务及所有补充的下界，保留边的双向方案实现半径十分之一。",
    "decls": [
      {
        "name": "Info.Triangle.all_overlaps",
        "module": "Information.TablesTriOverlap",
        "type": "Info.Triangle.all_overlaps : ∀ (i j : Info.Triangle.X),\n  Info.Tables.Equivalent (Info.Triangle.S i ∩ Info.Triangle.S j) (Info.Triangle.Q i) (Info.Triangle.Q j)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Triangle.desired",
        "module": "Information.TablesTriangle",
        "type": "Info.Triangle.desired : Info.Bayes.increment Info.Triangle.A Info.Triangle.J Info.Triangle.G = 1 / 4 ∧\n  Info.Bayes.increment Info.Triangle.A Info.Triangle.J Info.Triangle.H = 0",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Triangle.gains",
        "module": "Information.TablesTriangle",
        "type": "Info.Triangle.gains : ∀ (D : Info.Bayes.Exp Info.Triangle.X),\n  4 * Info.Bayes.increment Info.Triangle.A (Info.Bayes.prod Info.Triangle.A D) Info.Triangle.G =\n      Info.TV (D.W 0) (D.W 2) ∧\n    6 * Info.Bayes.increment Info.Triangle.A (Info.Bayes.prod Info.Triangle.A D) Info.Triangle.H =\n      Info.TV (D.W 0) (D.W 1) + Info.TV (D.W 1) (D.W 2)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Triangle.lower",
        "module": "Information.TablesTriBound",
        "type": "Info.Triangle.lower : ∀ (D : Info.Bayes.Exp Info.Triangle.X), 1 / 10 ≤ Info.Triangle.gap D",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Triangle.forward_row",
        "module": "Information.TablesTriRadius",
        "type": "Info.Triangle.forward_row : ∀ (x : Info.Triangle.X),\n  ∑ z,\n      (Info.Triangle.A.W x).p z *\n        Info.TV (Info.Triangle.Q z x) (Info.Tables.post Info.Triangle.D (Info.Triangle.forward z) x) ≤\n    1 / 10",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Triangle.backward_row",
        "module": "Information.TablesTriRadius",
        "type": "Info.Triangle.backward_row : ∀ (x : Info.Triangle.X),\n  ∑ z,\n      (Info.Triangle.A.W x).p z *\n        Info.TV (Info.Triangle.D x) (Info.Tables.post (Info.Triangle.Q z) (Info.Triangle.backwards z) x) =\n    1 / 10",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Triangle.radius_triangle",
        "module": "Information.TablesTriRadius",
        "type": "Info.Triangle.radius_triangle : Info.Bayes.radius Info.Triangle.A Info.Triangle.J = 1 / 10",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P6",
    "title": "From a single dilution to arbitrary mixtures",
    "zh": "从一次稀释到任意混合",
    "page": 33,
    "file": "sections/observations.tex",
    "start": 67,
    "end": 85,
    "label": "prop:single-dilution",
    "note": "已核单一内部稀释概率，等分保持的一阶条件，表示唯一、所有混合仿射和后处理单调。",
    "decls": [
      {
        "name": "Info.Obs.single_dilution",
        "module": "Information.AggDilution",
        "type": "@Info.Obs.single_dilution : ∀ {X : Type} [inst : Fintype X] {F : Info.Bayes.Exp X → ℝ} [inst_1 : Nonempty X] {q : ℝ}\n  {hq : q ∈ Set.Icc 0 1},\n  Info.Obs.Score F →\n    0 < q →\n      q < 1 →\n        (Info.Obs.Dilution F q hq ↔ ∃! p, Info.Obs.represents F p) ∧\n          (Info.Obs.Dilution F q hq → Info.Obs.Affine F) ∧\n            (Info.Obs.Dilution F q hq → ∀ (P Q : Info.Bayes.Exp X), Info.Tables.Supplies Set.univ P.W Q.W → F P ≤ F Q)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.criterion",
        "module": "Information.AggDilution",
        "type": "@Info.Obs.criterion : ∀ {X : Type} [inst : Fintype X] {F : Info.Bayes.Exp X → ℝ} [inst_1 : Nonempty X] {q : ℝ}\n  {hq : q ∈ Set.Icc 0 1},\n  Info.Obs.Score F →\n    0 < q →\n      q < 1 →\n        (Info.Obs.Local F q hq ↔ Info.Obs.Dilution F q hq) ∧\n          (Info.Obs.Dilution F q hq ↔ Info.Obs.Affine F) ∧ (Info.Obs.Affine F ↔ ∃! p, Info.Obs.represents F p)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.Param.score",
        "module": "Information.AggDilution",
        "type": "@Info.Obs.Param.score : ∀ {X : Type} [inst : Fintype X] (p : Info.Obs.Param X),\n  Info.Obs.Score (Info.Obs.formula p.t p.states)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.boundary_choice",
        "module": "Information.AggChoice",
        "type": "Info.Obs.boundary_choice : ∀ (R : Info.Obs.Extension),\n  Info.Obs.Stable R ↔\n    (∀ {X : Type} [inst : Fintype X] (t : Info.Law X), R.sel t = Info.Obs.pos t) ∨\n      ∀ {X : Type} [inst : Fintype X] (t : Info.Law X), R.sel t = Set.univ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C4",
    "title": "Two boundary extensions",
    "zh": "两种边界延拓",
    "page": 33,
    "file": "sections/observations.tex",
    "start": 120,
    "end": 128,
    "label": "cor:boundary-extensions",
    "note": "从逐次合并和重排到满射，两个选择全局一致。只对原文指定的支撑延伸族。",
    "decls": [
      {
        "name": "Info.Obs.boundary_choice",
        "module": "Information.AggChoice",
        "type": "Info.Obs.boundary_choice : ∀ (R : Info.Obs.Extension),\n  Info.Obs.Stable R ↔\n    (∀ {X : Type} [inst : Fintype X] (t : Info.Law X), R.sel t = Info.Obs.pos t) ∨\n      ∀ {X : Type} [inst : Fintype X] (t : Info.Law X), R.sel t = Set.univ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.Stable.group",
        "module": "Information.AggMerge",
        "type": "@Info.Obs.Stable.group : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  {R : Info.Obs.Extension},\n  Info.Obs.Stable R →\n    ∀ (t : Info.Law X) (K : Info.Channel Y Z) (f : X → Y),\n      Function.Surjective f → Info.Obs.transform t (R.sel t) (K ∘ f) = Info.Obs.transform (t.map f) (R.sel (t.map f)) K",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P7",
    "title": "A finite test for equivalence",
    "zh": "等价性的有限检验",
    "page": 35,
    "file": "sections/observations.tex",
    "start": 214,
    "end": 225,
    "label": "prop:hellinger-grid",
    "note": "每个实验分别限制正比例方向个数，使用同一个网格，不要求合并方向数小于 m。",
    "decls": [
      {
        "name": "Info.Rank.finite_test",
        "module": "Information.RankDirections",
        "type": "@Info.Rank.finite_test : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z] {m : ℕ}\n  (K : Info.Channel X Y) (W : Info.Channel X Z) [inst_3 : Nonempty X],\n  0 < m →\n    Info.Rank.directionsLe K m →\n      Info.Rank.directionsLe W m →\n        (Info.Tables.Equivalent Set.univ K W ↔\n          ∀ (k : X → ℕ),\n            ∑ i, k i = 2 * m - 1 →\n              Info.Rank.hell K (Info.Rank.grid (2 * m - 1) k) = Info.Rank.hell W (Info.Rank.grid (2 * m - 1) k))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.hellinger_grid",
        "module": "Information.RankGrid",
        "type": "@Info.Rank.hellinger_grid : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z] {m : ℕ}\n  (p : Info.Rank.Law X) (K : Info.Channel X Y) (W : Info.Channel X Z),\n  0 < m →\n    (Info.Rank.suppPost p K).card ≤ m →\n      (Info.Rank.suppPost p W).card ≤ m →\n        (Info.Tables.Equivalent Set.univ K W ↔\n          ∀ (k : X → ℕ),\n            ∑ i, k i = 2 * m - 1 →\n              Info.Rank.hell K (Info.Rank.grid (2 * m - 1) k) = Info.Rank.hell W (Info.Rank.grid (2 * m - 1) k))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P8",
    "title": "Conditional mutual information",
    "zh": "条件互信息",
    "page": 35,
    "file": "sections/observations.tex",
    "start": 263,
    "end": 276,
    "label": "prop:conditional-slope",
    "note": "任意先验仅正支撑贡献。右导数、粗化条件似然比和进一步观察链式法则。",
    "decls": [
      {
        "name": "Info.Rank.conditional_slope",
        "module": "Information.RankSlope",
        "type": "@Info.Rank.conditional_slope : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  (p : Info.Law X) (K : Info.Channel X Y) (J : Info.Channel X Z) (f : Z → Y),\n  Info.Rank.projects K J f →\n    Info.Rank.conditionalI p K J f = ∑ i ∈ {i | 0 < p.p i}, p.p i * derivWithin (Info.Rank.L p K J i) (Set.Ici 0) 0",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.state_slope",
        "module": "Information.RankSlope",
        "type": "@Info.Rank.state_slope : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z] (p : Info.Law X)\n  (K : Info.Channel X Y) (J : Info.Channel X Z) (f : Z → Y),\n  Info.Rank.projects K J f →\n    ∀ {i : X}, 0 < p.p i → HasDerivWithinAt (Info.Rank.L p K J i) (Info.Rank.stateInfo p K J f i) (Set.Ici 0) 0",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.conditional_chain",
        "module": "Information.RankSlope",
        "type": "@Info.Rank.conditional_chain : ∀ {X Y Z T : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]\n  [inst_3 : Fintype T] (p : Info.Law X) (K : Info.Channel X Y) (J : Info.Channel X Z) (f : Z → Y) (R : Info.Channel X T)\n  (g : T → Z),\n  Info.Rank.projects K J f →\n    Info.Rank.projects J R g →\n      Info.Rank.conditionalI p K R (f ∘ g) = Info.Rank.conditionalI p K J f + Info.Rank.conditionalI p J R g",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L5",
    "title": "Equivalence on the surviving states",
    "zh": "在保留状态上的等价性",
    "page": 36,
    "file": "sections/observations.tex",
    "start": 342,
    "end": 348,
    "label": "lem:branch-cancellation",
    "note": "同一 K，分支允许空支撑。正反向分别使用乘积与有标签的随机核。",
    "decls": [
      {
        "name": "Info.Rank.branch_cancellation",
        "module": "Information.RankBranch",
        "type": "@Info.Rank.branch_cancellation : ∀ {X Y Z T : Type} [inst : Fintype X] [inst : Fintype Y] [inst_1 : Fintype Z]\n  [inst_2 : Fintype T] (K : Info.Channel X Y) (B : Info.Channel X Z) (C : Info.Channel X T) [inst_3 : Nonempty X],\n  Info.Tables.Equivalent Set.univ (Info.Rank.sameProduct K B) (Info.Rank.sameProduct K C) ↔\n    ∀ (y : Y), Info.Tables.Equivalent (Info.Rank.branch K y) B C",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T7",
    "title": "Independent factorization and cancellation",
    "zh": "独立分解与消去",
    "page": 37,
    "file": "sections/observations.tex",
    "start": 384,
    "end": 409,
    "label": "thm:observation-cancellation",
    "note": "删除零列、合并正比例列后的二分图以无重复顶点路径定义圈。多项等价和严格反例。存在性用各分支恒定的映射构造独立实验。",
    "decls": [
      {
        "name": "Info.Rank.independent_factorization",
        "module": "Information.RankCancel",
        "type": "@Info.Rank.independent_factorization : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nontrivial X] (A : Info.Bayes.Exp X),\n  (Info.Rank.allFactors A ↔ ¬Info.Rank.cycle (Info.Rank.branch (Info.Rank.merged A).W)) ∧\n    (Info.Rank.uniqueFactors A ↔ Info.Rank.positiveColumn A.W) ∧\n      (Info.Rank.uniqueFactors A ↔ Info.Rank.cancelsEq A) ∧\n        (Info.Rank.uniqueExist A ↔ Info.Rank.cancelsOrder A) ∧\n          (Info.Rank.cancelsOrder A ↔ Info.Rank.isJ A) ∧\n            (Info.Rank.cancelsOrder A ↔ Info.Rank.hasInverse A) ∧\n              (Info.Rank.cancelsEq A →\n                ¬Info.Rank.cancelsOrder A →\n                  ∃ B C,\n                    (¬Info.Rank.dom B C ∧ ¬Info.Rank.dom C B) ∧\n                      Info.Rank.dom (Info.Rank.joinE A B) (Info.Rank.joinE A C) ∧\n                        ¬Info.Rank.dom (Info.Rank.joinE A C) (Info.Rank.joinE A B))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.existence",
        "module": "Information.RankExistence",
        "type": "@Info.Rank.existence : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nonempty X] (A : Info.Bayes.Exp X),\n  Info.Rank.allFactors A ↔ ¬Info.Rank.cycle (Info.Rank.branch (Info.Rank.merged A).W)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.forest_iff",
        "module": "Information.Incidence",
        "type": "@Info.Rank.forest_iff : ∀ {X Y : Type} [inst : Finite X] [inst : Finite Y] (S : Y → Set X),\n  Info.Rank.gForest S ↔ ¬Info.Rank.cycle S",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.incidence_join",
        "module": "Information.Stars",
        "type": "@Info.Rank.incidence_join : ∀ {X Y : Type} {S : Y → Set X} [inst : Fintype X] [inst : Fintype Y] [inst : Nonempty Y],\n  ¬Info.Rank.cycle S → ∃ E, Info.Tables.Join S E Set.univ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.stars_join",
        "module": "Information.Stars",
        "type": "@Info.Rank.stars_join : ∀ {X Y : Type} {S : Y → Set X} [inst : Fintype Y] [inst : Nonempty Y],\n  Info.Rank.gForest S →\n    ∀ (c : X → Y),\n      (∀ (x : X) (y : Y), x ∈ S y → x ∈ S (c x)) →\n        ∃ E, Info.Tables.Extends (Info.Rank.Stars S c) E ∧ Info.Tables.Join S E Set.univ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.forest_inter",
        "module": "Information.Stars",
        "type": "@Info.Rank.forest_inter : ∀ {X Y : Type} {S : Y → Set X},\n  Info.Rank.gForest S → ∀ {i j : Y}, i ≠ j → (S i ∩ S j).Subsingleton",
        "axioms": []
      },
      {
        "name": "Info.Rank.cycle",
        "module": "Information.Incidence",
        "type": "@Info.Rank.cycle : {X Y : Type} → (Y → Set X) → Prop",
        "axioms": []
      },
      {
        "name": "Info.Rank.merged",
        "module": "Information.RankMerged",
        "type": "@Info.Rank.merged : {X : Type} → [inst : Fintype X] → [inst : Nonempty X] → Info.Bayes.Exp X → Info.Bayes.Exp X",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.uniqueness",
        "module": "Information.RankUniq",
        "type": "@Info.Rank.uniqueness : ∀ {X : Type} [inst : Fintype X] [inst : Nontrivial X] (A : Info.Bayes.Exp X),\n  Info.Rank.uniqueFactors A ↔ Info.Rank.positiveColumn A.W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.cancels_iff",
        "module": "Information.RankUniq",
        "type": "@Info.Rank.cancels_iff : ∀ {X : Type} [inst : Fintype X] [inst : Nontrivial X] (A : Info.Bayes.Exp X),\n  Info.Rank.cancelsEq A ↔ Info.Rank.positiveColumn A.W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.unique_factorization",
        "module": "Information.RankCancel",
        "type": "@Info.Rank.unique_factorization : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nontrivial X] (A : Info.Bayes.Exp X),\n  (Info.Rank.uniqueExist A ↔ Info.Rank.cancelsOrder A) ∧\n    (Info.Rank.cancelsOrder A ↔ Info.Rank.isJ A) ∧ (Info.Rank.cancelsOrder A ↔ Info.Rank.hasInverse A)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.strict_comparison",
        "module": "Information.RankCancel",
        "type": "@Info.Rank.strict_comparison : ∀ {X : Type} [inst : Fintype X] [inst : Nontrivial X] {A : Info.Bayes.Exp X},\n  Info.Rank.cancelsEq A →\n    ¬Info.Rank.cancelsOrder A →\n      ∃ B C,\n        (¬Info.Rank.dom B C ∧ ¬Info.Rank.dom C B) ∧\n          Info.Rank.dom (Info.Rank.joinE A B) (Info.Rank.joinE A C) ∧\n            ¬Info.Rank.dom (Info.Rank.joinE A C) (Info.Rank.joinE A B)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C5",
    "title": "Division of experiments",
    "zh": "实验的除法",
    "page": 38,
    "file": "sections/observations.tex",
    "start": 499,
    "end": 512,
    "label": "cor:experiment-quotient",
    "note": "实验商类上的实际序同构，取任意逆像代表，充分补充上集、零半径和连续除法。",
    "decls": [
      {
        "name": "Info.Rank.multiplication",
        "module": "Information.RankDivision",
        "type": "@Info.Rank.multiplication : {X : Type} →\n  [inst : Fintype X] →\n    [inst : Nontrivial X] →\n      {A : Info.Bayes.Exp X} → Info.Rank.cancelsOrder A → Info.Rank.EClass X ≃o ↑(Set.Ici (Info.Rank.cls A))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.multiplication_formula",
        "module": "Information.RankDivision",
        "type": "@Info.Rank.multiplication_formula : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nontrivial X] {A : Info.Bayes.Exp X}\n  (ho : Info.Rank.cancelsOrder A) (B : Info.Bayes.Exp X),\n  ↑((Info.Rank.multiplication ho) (Info.Rank.cls B)) = Info.Rank.cls (Info.Rank.joinE A B)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.inverse_class",
        "module": "Information.RankDivision",
        "type": "@Info.Rank.inverse_class : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nontrivial X] {A : Info.Bayes.Exp X}\n  (ho : Info.Rank.cancelsOrder A) (D : Info.Bayes.Exp X) (hd : Info.Rank.dom D A) (B : Info.Bayes.Exp X),\n  (Info.Rank.multiplication ho).symm ⟨Info.Rank.cls D, (Info.Rank.cls_le A D).mpr hd⟩ = Info.Rank.cls B ↔\n    B ∈ Info.Rank.factors A D",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.division",
        "module": "Information.RankDivision",
        "type": "@Info.Rank.division : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nontrivial X] {A : Info.Bayes.Exp X},\n  Info.Rank.cancelsOrder A →\n    ∀ (D : Info.Bayes.Exp X),\n      Info.Rank.dom D A →\n        (Info.Rank.factors A D).Nonempty ∧\n          (∀ Q ∈ Info.Rank.factors A D, Info.Bayes.supplements A D = {B | Info.Rank.dom B Q}) ∧\n            Info.Bayes.radius A D = 0",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.division_law",
        "module": "Information.RankProducts",
        "type": "@Info.Rank.division_law : ∀ {X : Type} {A B C D F G : Info.Bayes.Exp X},\n  Info.Rank.cancelsOrder A →\n    B ∈ Info.Rank.factors A D →\n      C ∈ Info.Rank.factors D F → G ∈ Info.Rank.factors A F → Info.Rank.iso G (Info.Rank.joinE B C)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P9",
    "title": "Composition of decision values",
    "zh": "决策价值的复合",
    "page": 39,
    "file": "sections/operations.tex",
    "start": 39,
    "end": 50,
    "label": "prop:channel-operations",
    "note": "任意实矩阵，限制行不重新归一，保留空部分。",
    "decls": [
      {
        "name": "Info.Scale.compose_values",
        "module": "Information.ScaleOps",
        "type": "@Info.Scale.compose_values : ∀ {X U : Type} [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Nonempty U]\n  (A B : Info.Scale.Chan) (F : X → U → ℝ),\n  (Info.Scale.value (Info.Scale.plus A B) F =\n      Info.peak fun s => Info.Scale.value A (Info.Scale.rest F s) + Info.Scale.value B (Info.Scale.rest F sᶜ)) ∧\n    (Info.Scale.value (Info.Scale.times A B) F = Info.peak fun f => Info.Scale.value A (Info.Scale.response B F f)) ∧\n      Info.Scale.value (Info.Scale.times A B) F = Info.peak fun e => Info.Scale.value B (Info.Scale.response A F e)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.gain_eq",
        "module": "Information.ScaleOps",
        "type": "@Info.Scale.gain_eq : ∀ {X U : Type} [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Nonempty U] (A : Info.Scale.Chan)\n  (F : X → U → ℝ) (e : X → A.X) (d : A.Y → U), Info.Scale.gain A F e d = Info.dot F (Info.play A.W (e, d))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.response_N",
        "module": "Information.ScaleOps",
        "type": "@Info.Scale.response_N : ∀ {X U : Type} [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Nonempty U]\n  (B : Info.Scale.Chan) (F : X → U → ℝ) (f : X → B.X), Info.N (Info.Scale.response B F f) = Info.N F",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C6",
    "title": "The algebra of information",
    "zh": "信息的代数结构",
    "page": 40,
    "file": "sections/operations.tex",
    "start": 71,
    "end": 76,
    "label": "cor:information-semiring",
    "note": "相互模拟的商，另加零。核对半环实例和保序。",
    "decls": [
      {
        "name": "Info.Scale.Algebra.cls_eq",
        "module": "Information.ScaleRing",
        "type": "@Info.Scale.Algebra.cls_eq : ∀ {A B : Info.Scale.Chan}, Info.Scale.cls A = Info.Scale.cls B ↔ Info.Scale.equiv A B",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Algebra.cls_le",
        "module": "Information.ScaleRing",
        "type": "@Info.Scale.Algebra.cls_le : ∀ {A B : Info.Scale.Chan}, Info.Scale.cls A ≤ Info.Scale.cls B ↔ A ≤ B",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Algebra.ordered",
        "module": "Information.ScaleRing",
        "type": "Info.Scale.Algebra.ordered : ∀ (a b c d : Info.Scale.Algebra), a ≤ b → c ≤ d → a + c ≤ b + d ∧ a * c ≤ b * d",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Algebra.tag_add",
        "module": "Information.ScaleRing",
        "type": "Info.Scale.Algebra.tag_add : ∀ (A : Info.Scale.Chan) (n : ℕ+),\n  Info.Scale.cls (Info.Scale.tag A n) = ↑n • Info.Scale.cls A",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Algebra.one_ref",
        "module": "Information.ScaleRing",
        "type": "Info.Scale.Algebra.one_ref : 1 = Info.Scale.cls (Info.Scale.J 1)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P10",
    "title": "Change of background",
    "zh": "背景的改变",
    "page": 41,
    "file": "sections/operations.tex",
    "start": 136,
    "end": 146,
    "label": "prop:background",
    "note": "两种拆分、交互项对称和最大损失上界。",
    "decls": [
      {
        "name": "Info.Scale.change_background",
        "module": "Information.ScaleLaws",
        "type": "@Info.Scale.change_background : ∀ {X U : Type} [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Nonempty U]\n  (A B C : Info.Scale.Chan) (F : X → U → ℝ),\n  Info.Scale.incr A (Info.Scale.times B C) F = Info.Scale.incr A B F + Info.Scale.incr (Info.Scale.times A B) C F ∧\n    Info.Scale.incr A (Info.Scale.times B C) F = Info.Scale.incr A C F + Info.Scale.incr (Info.Scale.times A C) B F ∧\n      Info.Scale.gamma A B C F = Info.Scale.incr (Info.Scale.times A B) C F - Info.Scale.incr A C F ∧\n        Info.loss 1 (Info.Scale.times A C).W (Info.Scale.times (Info.Scale.times A B) C).W ≤\n          Info.loss 1 A.W (Info.Scale.times A B).W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.product_loss",
        "module": "Information.ScaleLaws",
        "type": "Info.Scale.product_loss : ∀ (A B C : Info.Scale.Chan),\n  Info.loss 1 (Info.Scale.times A C).W (Info.Scale.times B C).W ≤ Info.loss 1 A.W B.W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L6",
    "title": "Range of a simulation",
    "zh": "模拟的像集大小",
    "page": 42,
    "file": "sections/operations.tex",
    "start": 238,
    "end": 248,
    "label": "lem:range",
    "note": "最小平均像大小取得，标签分离，正质量样本用循环窗口截断。",
    "decls": [
      {
        "name": "Info.Scale.simulation_range",
        "module": "Information.ScaleOverlap",
        "type": "Info.Scale.simulation_range : ∀ (A : Info.Scale.Chan) (d : ℕ+),\n  ↑↑(Info.Scale.a A) / Info.Scale.r A ≤ 1 - Info.loss 1 (Info.Scale.J (Info.Scale.a A)).W A.W ∧\n    ↑(Info.Scale.a (Info.Scale.tag A d)) = ↑d * ↑(Info.Scale.a A) ∧\n      Info.Scale.r (Info.Scale.tag A d) = ↑↑d * Info.Scale.r A ∧\n        ∀ (N : ℕ+), Info.Scale.tag A d ≤ Info.Scale.J N → ↑↑d * Info.Scale.r A ≤ ↑↑N",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.overlap_bound",
        "module": "Information.ScaleOverlap",
        "type": "Info.Scale.overlap_bound : ∀ (A : Info.Scale.Chan),\n  ↑↑(Info.Scale.a A) / Info.Scale.r A ≤ 1 - Info.loss 1 (Info.Scale.J (Info.Scale.a A)).W A.W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.a_tag",
        "module": "Information.ScaleTag",
        "type": "Info.Scale.a_tag : ∀ (A : Info.Scale.Chan) (n : ℕ+), ↑(Info.Scale.a (Info.Scale.tag A n)) = ↑n * ↑(Info.Scale.a A)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.r_tag",
        "module": "Information.ScaleTag",
        "type": "Info.Scale.r_tag : Info.Scale.Homogeneous Info.Scale.r",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "E2",
    "title": "A ternary erasure",
    "zh": "三元擦除信道",
    "page": 43,
    "file": "sections/operations.tex",
    "start": 276,
    "end": 295,
    "label": "ex:ternary-return",
    "note": "三输入四输出、擦除一半。四索引协议保存联合分布。",
    "decls": [
      {
        "name": "Info.Scale.ternary_erasure",
        "module": "Information.ScaleErase",
        "type": "Info.Scale.ternary_erasure : Info.Scale.r Info.Scale.E = 2 ∧\n  Info.Scale.a Info.Scale.E = 1 ∧\n    Info.Scale.b Info.Scale.E = 3 ∧ Info.Scale.tag Info.Scale.E 2 ≤ Info.Scale.J 4 ∧ ¬Info.Scale.E ≤ Info.Scale.J 2",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.borrow_E",
        "module": "Information.ScaleErase",
        "type": "Info.Scale.borrow_E : Info.Scale.tag Info.Scale.E 2 ≤ Info.Scale.J 4",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P11",
    "title": "Two minimal supplements",
    "zh": "两个极小补充",
    "page": 43,
    "file": "sections/operations.tex",
    "start": 324,
    "end": 332,
    "label": "prop:two-supplements",
    "note": "两个上集的并，两个不可比极小类，无最小元。",
    "decls": [
      {
        "name": "Info.Scale.two_minimal",
        "module": "Information.ScaleSupp",
        "type": "Info.Scale.two_minimal : {X | Info.Scale.sufficient X} = Set.Ici Info.Scale.E ∪ Set.Ici (Info.Scale.J 2) ∧\n  ¬Info.Scale.E ≤ Info.Scale.J 2 ∧\n    ¬Info.Scale.J 2 ≤ Info.Scale.E ∧\n      (∀ (X : Info.Scale.Chan),\n          Info.Scale.minimal X ↔ Info.Scale.equiv X Info.Scale.E ∨ Info.Scale.equiv X (Info.Scale.J 2)) ∧\n        ¬∃ X, Info.Scale.least X",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.bit_cancel",
        "module": "Information.ScaleSupp",
        "type": "@Info.Scale.bit_cancel : ∀ {A B : Info.Scale.Chan},\n  Info.Scale.tag B 2 ≤ Info.Scale.tag A 2 → ¬Info.Scale.J 2 ≤ A → B ≤ A",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L7",
    "title": "Comparison with references",
    "zh": "与标尺的比较",
    "page": 44,
    "file": "sections/comparisons.tex",
    "start": 12,
    "end": 27,
    "label": "lem:reference",
    "note": "上下非空，稠密时严格间隙含标尺，后半另需端点可达。",
    "decls": [
      {
        "name": "Info.Scale.Ref.interval",
        "module": "Information.Scale",
        "type": "@Info.Scale.Ref.interval : ∀ {X : Type u_1} {D : Type u_2} [inst : Preorder X] (R : Info.Scale.Ref X D) (U : X),\n  {z | ∃ f, R.Cal f ∧ f U = z} = Set.Icc (R.low U) (R.high U)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Ref.criterion",
        "module": "Information.Scale",
        "type": "@Info.Scale.Ref.criterion : ∀ {X : Type u_1} {D : Type u_2} [inst : Preorder X] (R : Info.Scale.Ref X D) (U : X),\n  R.Attained U →\n    (R.low U < R.high U → ∃ i, R.t i ∈ Set.Ioo (R.low U) (R.high U)) →\n      (R.Compares U ↔ R.low U = R.high U) ∧ (R.Agrees U ↔ R.low U = R.high U) ∧ (R.Equivalent U ↔ R.low U = R.high U)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Ref.dense_gap",
        "module": "Information.Scale",
        "type": "@Info.Scale.Ref.dense_gap : ∀ {X : Type u_1} {D : Type u_2} [inst : Preorder X] (R : Info.Scale.Ref X D) (U : X)\n  (I : Set ℝ),\n  R.low U ∈ I →\n    R.high U ∈ I →\n      (∀ x ∈ I, ∀ y ∈ I, x < y → ∃ i, R.t i ∈ Set.Ioo x y) →\n        R.low U < R.high U → ∃ i, R.t i ∈ Set.Ioo (R.low U) (R.high U)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P12",
    "title": "Range of scalar measures",
    "zh": "标量度量的取值范围",
    "page": 44,
    "file": "sections/comparisons.tex",
    "start": 42,
    "end": 60,
    "label": "prop:additive-range",
    "note": "真实模拟关系下两段值域和弱条件，逐 n 误差及极限，有限耦合与连续均匀随机移位均已验证。",
    "decls": [
      {
        "name": "Info.Scale.scalar_range",
        "module": "Information.ScaleIntervals",
        "type": "Info.Scale.scalar_range : ∀ (A : Info.Scale.Chan),\n  {z | ∃ f, Info.Scale.references.Cal f ∧ f A = z} = Set.Icc ↑↑(Info.Scale.a A) ↑↑(Info.Scale.b A) ∧\n    {z | ∃ f, Info.Scale.M f ∧ f A = z} = Set.Icc (↑↑(Info.Scale.a A)) (Info.Scale.r A) ∧\n      (∀ (n : ℕ+),\n          ↑↑(Info.Scale.b (Info.Scale.tag A n)) - ↑↑n * Info.Scale.r A ∈\n            Set.Icc 0 (↑(Info.Scale.dim A) - ↑↑(Info.Scale.a A))) ∧\n        {z | ∃ f, Info.Scale.Weak f ∧ f A = z} = Set.Icc (↑↑(Info.Scale.a A)) (Info.Scale.r A) ∧\n          ↑↑(Info.Scale.a A) = sSup (Set.range (Info.Scale.alphaRatio A)) ∧\n            Info.Scale.r A = sInf (Set.range (Info.Scale.betaRatio A)) ∧\n              Filter.Tendsto (Info.Scale.betaRatio A) Filter.atTop (nhds (Info.Scale.r A))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.integer_tails",
        "module": "Information.ScaleRound",
        "type": "Info.Scale.integer_tails : ∀ (A : Info.Scale.Chan) (n : ℕ+),\n  (∀ k ∈ Info.Scale.levels A, ∃ m, Info.Scale.tailMean A n k = ↑m) →\n    ↑↑(Info.Scale.b (Info.Scale.tag A n)) = ↑↑n * Info.Scale.r A",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Shift.fiber_volume",
        "module": "Information.ScaleRotationLaw",
        "type": "@Info.Scale.Shift.fiber_volume : ∀ {I : Type} [inst : Fintype I] (p : Info.Law I) (f : I → ℕ) (n : ℕ+) (j : Fin ↑n)\n  (i : I), MeasureTheory.volume (Info.Scale.Shift.fiber p f n j i) = ENNReal.ofReal (p.p i)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Shift.grid_marginal",
        "module": "Information.ScaleRotated",
        "type": "@Info.Scale.Shift.grid_marginal : ∀ {I : Type} [inst : Fintype I] (p : Info.Law I) (f : I → ℕ) (n : ℕ+),\n  Info.Scale.Marginal p (Info.Scale.Shift.gridLaw p f n)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Shift.actual_map",
        "module": "Information.ScaleRotated",
        "type": "Info.Scale.Shift.actual_map : ∀ (n : ℕ+) (A : Info.Scale.Chan),\n  Info.Scale.Realizes (Info.Scale.tag A n).W (Info.Scale.Shift.gridLaw (Info.Scale.opt A) Info.Scale.size n)\n    (Info.Scale.Shift.combine n A)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Shift.rotated_bound",
        "module": "Information.ScaleRotated",
        "type": "Info.Scale.Shift.rotated_bound : ∀ (n : ℕ+) (A : Info.Scale.Chan),\n  ↑↑(Info.Scale.b (Info.Scale.tag A n)) - ↑↑n * Info.Scale.r A ≤\n    ∑ k ∈ Info.Scale.levels A, (↑⌈Info.Scale.tailMean A n k⌉₊ - Info.Scale.tailMean A n k)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T8",
    "title": "Scalar completeness under exact substitution",
    "zh": "精确替代下的标量完备性",
    "page": 45,
    "file": "sections/comparisons.tex",
    "start": 118,
    "end": 134,
    "label": "thm:exact",
    "note": "保留任意大整数闭性，类内标尺与全体加性函数分开。",
    "decls": [
      {
        "name": "Info.Scale.scalar_exact",
        "module": "Information.ScaleExact",
        "type": "@Info.Scale.scalar_exact : ∀ {S : Set Info.Scale.Chan} (hJ : Info.Scale.ContainsJ S),\n  Info.Scale.UnboundedTags S →\n    (Info.Scale.HasScalar S ↔ Info.Scale.Total S) ∧\n      (Info.Scale.HasScalar S ↔ Info.Scale.Next S) ∧\n        (Info.Scale.HasScalar S ↔ Info.Scale.Tight S) ∧\n          (Info.Scale.HasScalar S ↔ Info.Scale.Noiseless S) ∧\n            (Info.Scale.HasScalar S ↔ Info.Scale.Agree S) ∧\n              (Info.Scale.HasScalar S →\n                Info.Scale.CalComplete hJ (Info.Scale.canonical S) ∧\n                  ∀ (f : ↑S → ℝ), Info.Scale.CalComplete hJ f → f = Info.Scale.canonical S)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.untagged_closed",
        "module": "Information.RankCheck",
        "type": "Info.Scale.untagged_closed : ∀ (S : Set Info.Scale.Chan),\n  Info.Scale.UnboundedTags S ↔ ∀ A ∈ S, ∀ (k : ℕ), ∃ n, k ≤ ↑n ∧ Info.Scale.times A (Info.Scale.J n) ∈ S",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.tag_product_eq",
        "module": "Information.RankCheck",
        "type": "Info.Scale.tag_product_eq : ∀ (A : Info.Scale.Chan) (n : ℕ+), Info.Scale.tag A n = Info.Scale.times A (Info.Scale.J n)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.noiseless_cal",
        "module": "Information.ScaleExact",
        "type": "@Info.Scale.noiseless_cal : ∀ {S : Set Info.Scale.Chan} (hJ : Info.Scale.ContainsJ S),\n  Info.Scale.Noiseless S → Info.Scale.CalComplete hJ (Info.Scale.canonical S)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.complete_unique",
        "module": "Information.ScaleExact",
        "type": "@Info.Scale.complete_unique : ∀ {S : Set Info.Scale.Chan} (hJ : Info.Scale.ContainsJ S),\n  Info.Scale.Noiseless S → ∀ {f : ↑S → ℝ}, Info.Scale.CalComplete hJ f → f = Info.Scale.canonical S",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P13",
    "title": "From guessing to simulation",
    "zh": "从猜测到模拟",
    "page": 47,
    "file": "sections/comparisons.tex",
    "start": 206,
    "end": 211,
    "label": "cor:list-sim",
    "note": "正整数消息与模拟预算，逐一比较实际最优成功率。",
    "decls": [
      {
        "name": "Info.Scale.list_sim",
        "module": "Information.ScaleSim",
        "type": "Info.Scale.list_sim : ∀ (A : Info.Scale.Chan) (m n : ℕ+),\n  Info.Scale.pm A m - ↑↑n / ↑↑m ≤ Info.Scale.simErr A n ∧\n    Info.Scale.simErr A n ≤ Info.Scale.pm A (2 * n + 1) ∧ Info.Scale.pm A (2 * n + 1) ≤ Info.Scale.pm A (2 * n)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.pm_best",
        "module": "Information.ScaleCodes",
        "type": "Info.Scale.pm_best : ∀ (A : Info.Scale.Chan) (m : ℕ+),\n  (∃ e d, Info.Scale.pm A m = Info.Scale.hit A m e d) ∧\n    ∀ (e : Fin ↑m → A.X) (d : A.Y → Fin ↑m), Info.Scale.hit A m e d ≤ Info.Scale.pm A m",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.code_upper",
        "module": "Information.ScaleSim",
        "type": "Info.Scale.code_upper : ∀ (A : Info.Scale.Chan) (n : ℕ+), Info.Scale.simErr A n ≤ Info.Scale.pm A (2 * n + 1)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L8",
    "title": "Two tails of the same law",
    "zh": "同一分布的两个尾部",
    "page": 48,
    "file": "sections/comparisons.tex",
    "start": 285,
    "end": 298,
    "label": "lem:window",
    "note": "在自然数上由尾差构造归一律，严格和非严格端点分开。",
    "decls": [
      {
        "name": "Info.Scale.window",
        "module": "Information.ScaleWindow",
        "type": "Info.Scale.window : ∀ (A : Info.Scale.Chan) (k l b : ℕ),\n  k ≤ l →\n    1 ≤ b →\n      Info.Scale.prob A {i | i ∉ Set.Ico k (l + b)} - (2 ^ b)⁻¹ ≤ Info.Scale.windowErr A k l ∧\n        Info.Scale.windowErr A k l ≤ Info.Scale.prob A {i | i ∉ Set.Icc k l}",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.window_values_all",
        "module": "Information.RankCheck",
        "type": "@Info.Scale.window_values_all : ∀ {X U : Type} [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Nonempty U]\n  (A : Info.Scale.Chan) (k l : ℕ) (F : X → U → ℝ),\n  (∀ (x : X) (u : U), 0 ≤ F x u) →\n    Info.N F ≤ 1 →\n      Info.Scale.value (Info.Scale.J (Info.Scale.powTwo k)) F - Info.Scale.prob A {i | i < k} ≤ Info.Scale.value A F ∧\n        Info.Scale.value A F ≤ Info.Scale.value (Info.Scale.J (Info.Scale.powTwo l)) F + Info.Scale.prob A {i | l < i}",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.window_values",
        "module": "Information.ScaleWindow",
        "type": "@Info.Scale.window_values : ∀ {X U : Type} [inst : Fintype X] [inst_1 : Fintype U] [inst_2 : Nonempty U]\n  [inst_3 : Nonempty X] (A : Info.Scale.Chan) (k l : ℕ) (F : X → U → ℝ),\n  (∀ (x : X) (u : U), 0 ≤ F x u) →\n    Info.N F ≤ 1 →\n      Info.Scale.value (Info.Scale.J (Info.Scale.powTwo k)) F - Info.Scale.prob A {i | i < k} ≤ Info.Scale.value A F ∧\n        Info.Scale.value A F ≤ Info.Scale.value (Info.Scale.J (Info.Scale.powTwo l)) F + Info.Scale.prob A {i | l < i}",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.law_tail",
        "module": "Information.ScaleWindow",
        "type": "Info.Scale.law_tail : ∀ (A : Info.Scale.Chan) (k : ℕ),\n  Info.Scale.prob A {i | k ≤ i} = Info.Scale.pm A (Info.Scale.powTwo k)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.law_total",
        "module": "Information.ScaleWindow",
        "type": "Info.Scale.law_total : ∀ (A : Info.Scale.Chan), HasSum (Info.Scale.mass A) 1",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L9",
    "title": "Rank thresholds",
    "zh": "名次阈值",
    "page": 48,
    "file": "sections/comparisons.tex",
    "start": 331,
    "end": 355,
    "label": "lem:threshold",
    "note": "有限长度四式和两组渐近判别均保留不等式方向，门槛处未断言收敛。",
    "decls": [
      {
        "name": "Info.Scale.rank_four",
        "module": "Information.ScaleThreshold",
        "type": "Info.Scale.rank_four : ∀ (A : Info.Scale.Chan) {n : ℕ},\n  0 < n →\n    ∀ {K r : ℝ},\n      0 < r →\n        r ≤ K →\n          ∀ (l N : ℕ+),\n            Info.Scale.pm A (Info.Scale.words r n) ≤ Info.Scale.threshold A K r n ∧\n              Info.Scale.threshold A K r n - (↑↑l - 1) * Info.Scale.frac n r ≤ Info.Scale.pm A l ∧\n                Info.Scale.simErr A (Info.Scale.powTwo (⌈↑n * r⌉₊ - 1)) ≤ Info.Scale.pm A (Info.Scale.words r n) ∧\n                  Info.Scale.threshold A K r n ≤ Info.Scale.simErr A N + ↑↑N * Info.Scale.frac n r",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Z_iff",
        "module": "Information.ScaleThreshold",
        "type": "@Info.Scale.Z_iff : ∀ {M : ℕ+} (A : Info.Scale.Chan) {n : ℕ},\n  0 < n →\n    ∀ (r : ℝ) (e : Fin ↑M → A.X) (i : Fin ↑M) (y : A.Y),\n      r ≤ Info.Scale.Z A n e i y ↔ i ∈ Info.Scale.keep A e (Info.Scale.len M n r) y",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.threshold_eq",
        "module": "Information.ScaleThreshold",
        "type": "Info.Scale.threshold_eq : ∀ (A : Info.Scale.Chan) {n : ℕ},\n  0 < n →\n    ∀ (K r : ℝ),\n      Info.Scale.threshold A K r n =\n        Info.Scale.lists A (Info.Scale.words K n) (Info.Scale.len (Info.Scale.words K n) n r)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.rank_two",
        "module": "Information.ScaleRankRates",
        "type": "@Info.Scale.rank_two : ∀ {K r : ℝ} (A : Info.Scale.SeriesChan),\n  0 < r →\n    r ≤ K →\n      (↑r < Info.Scale.Ctx A → Filter.Tendsto (fun n => Info.Scale.threshold (A n) K r n) Filter.atTop (nhds 1)) ∧\n        (Filter.Tendsto (fun n => Info.Scale.threshold (A n) K r n) Filter.atTop (nhds 1) → ↑r ≤ Info.Scale.Ctx A) ∧\n          (Info.Scale.Csim A < ↑r → Filter.Tendsto (fun n => Info.Scale.threshold (A n) K r n) Filter.atTop (nhds 0)) ∧\n            (Filter.Tendsto (fun n => Info.Scale.threshold (A n) K r n) Filter.atTop (nhds 0) → Info.Scale.Csim A ≤ ↑r)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "D8",
    "title": "First-order substitution",
    "zh": "一阶替代",
    "page": 50,
    "file": "sections/capacity.tex",
    "start": 14,
    "end": 25,
    "label": "def:first",
    "note": "从任意随 n 变化的有限非空信道出发。索引额外允许 n=0，不影响极限。",
    "decls": [
      {
        "name": "Info.Scale.First",
        "module": "Information.First",
        "type": "Info.Scale.First : Info.Scale.SeriesChan → Info.Scale.SeriesChan → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.FirstEquiv",
        "module": "Information.First",
        "type": "Info.Scale.FirstEquiv : Info.Scale.SeriesChan → Info.Scale.SeriesChan → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.ref",
        "module": "Information.First",
        "type": "Info.Scale.ref : ℝ → Info.Scale.SeriesChan",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.reversibleAt",
        "module": "Information.First",
        "type": "Info.Scale.reversibleAt : Info.Scale.SeriesChan → ℝ → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.reversibleClass",
        "module": "Information.First",
        "type": "Info.Scale.reversibleClass : Set Info.Scale.SeriesChan → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.First.trans",
        "module": "Information.FirstOrder",
        "type": "@Info.Scale.First.trans : ∀ {A B C : Info.Scale.SeriesChan},\n  Info.Scale.First A B → Info.Scale.First B C → Info.Scale.First A C",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T9",
    "title": "Scalar completeness under first-order substitution",
    "zh": "一阶替代下的标量完备性",
    "page": 50,
    "file": "sections/capacity.tex",
    "start": 37,
    "end": 61,
    "label": "thm:first",
    "note": "按可靠消息序列极限下确界的上确界与模拟序列极限上确界的下确界，使用扩展实数。只在类结论假设模拟率有限。",
    "decls": [
      {
        "name": "Info.Scale.Domain.interval",
        "module": "Information.Complete",
        "type": "Info.Scale.Domain.interval : ∀ (D : Info.Scale.Domain) (x : D.Obj),\n  {v | ∃ g, D.rulers.Cal g ∧ g x = v} = Set.Icc (D.low x) (D.high x)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Domain.scalar_first",
        "module": "Information.Complete",
        "type": "Info.Scale.Domain.scalar_first : ∀ (D : Info.Scale.Domain),\n  ((∃ f, D.Complete f) ↔ ∀ (x : D.Obj), D.rulers.Compares x) ∧\n    ((∀ (x : D.Obj), D.rulers.Compares x) ↔ ∀ (x : D.Obj), D.low x = D.high x) ∧\n      ((∀ (x : D.Obj), D.low x = D.high x) ↔ Info.Scale.reversibleClass D.members) ∧\n        (Info.Scale.reversibleClass D.members ↔ ∀ (x : D.Obj), D.rulers.Agrees x) ∧\n          (Info.Scale.reversibleClass D.members →\n            D.Complete D.low ∧ D.rulers.Cal D.low ∧ ∀ (f : D.Obj → ℝ), D.rulers.Cal f → f = D.low)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.first_concentrate",
        "module": "Information.Concentration",
        "type": "@Info.Scale.first_concentrate : ∀ {R : ℝ} (A : Info.Scale.SeriesChan),\n  0 ≤ R →\n    (Info.Scale.FirstEquiv A (Info.Scale.ref R) ↔ Info.Scale.Ctx A = ↑R ∧ Info.Scale.Csim A = ↑R) ∧\n      (Info.Scale.FirstEquiv A (Info.Scale.ref R) ↔ Info.Scale.concentrates A R)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.rate_references",
        "module": "Information.Rates",
        "type": "@Info.Scale.rate_references : ∀ {R : ℝ} (A : Info.Scale.SeriesChan),\n  0 ≤ R →\n    (Info.Scale.First A (Info.Scale.ref R) ↔ ↑R ≤ Info.Scale.Ctx A) ∧\n      (Info.Scale.First (Info.Scale.ref R) A ↔ Info.Scale.Csim A ≤ ↑R)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Ctx",
        "module": "Information.Rates",
        "type": "Info.Scale.Ctx : Info.Scale.SeriesChan → EReal",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Csim",
        "module": "Information.Rates",
        "type": "Info.Scale.Csim : Info.Scale.SeriesChan → EReal",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.shift_upper",
        "module": "Information.Shift",
        "type": "Info.Scale.shift_upper : ∀ (A : Info.Scale.Chan) (M d j : ℕ+),\n  Info.Scale.pm (Info.Scale.tag A d) M ≤ Info.Scale.pm A j + (1 - Info.Scale.pm A j) * (↑↑d * (↑↑j - 1) / ↑↑M)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.shift_lower",
        "module": "Information.Shift",
        "type": "Info.Scale.shift_lower : ∀ (A : Info.Scale.Chan) (M d j : ℕ+),\n  ↑M ≤ ↑j * ↑d → Info.Scale.pm A j ≤ Info.Scale.pm (Info.Scale.tag A d) M",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C7",
    "title": "Prediction without extra bits",
    "zh": "无额外比特的预测",
    "page": 51,
    "file": "sections/capacity.tex",
    "start": 117,
    "end": 130,
    "label": "cor:original-budget",
    "note": "真实分数，任意非空题族。附录两个精确公式允许无界预测器，外层误差用扩展实数。先固定扰动再取块长极限。D true 是半宽，另证整宽极限。",
    "decls": [
      {
        "name": "Info.Scale.Prediction.original_budget",
        "module": "Information.Prediction",
        "type": "Info.Scale.Prediction.original_budget : ∀ (F : Info.Scale.Prediction.Family) (R : ℝ),\n  0 ≤ R →\n    ((∀ (A : Info.Scale.SeriesChan),\n        Info.Scale.FirstEquiv A (Info.Scale.ref R) →\n          Filter.Tendsto (Info.Scale.Prediction.dev F R A) Filter.atTop (nhds 0)) ↔\n      Filter.Tendsto (fun η => Filter.limsup (Info.Scale.Prediction.width F R η) Filter.atTop)\n        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Prediction.budget_prediction",
        "module": "Information.BudgetLower",
        "type": "@Info.Scale.Prediction.budget_prediction : ∀ {R : ℝ} (F : Info.Scale.Prediction.Family),\n  0 ≤ R →\n    Info.Scale.Prediction.E F R (Info.Scale.Prediction.original F R) = ↑(Info.Scale.Prediction.D F R false) ∧\n      Info.Scale.Prediction.optimal F R = ↑(Info.Scale.Prediction.D F R true)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Prediction.D_limit",
        "module": "Information.Budget",
        "type": "Info.Scale.Prediction.D_limit : ∀ (F : Info.Scale.Prediction.Family) (R : ℝ) (half : Bool),\n  Filter.Tendsto (fun η => Info.Scale.Prediction.edge F R η half) (nhdsWithin 0 (Set.Ioi 0))\n    (nhds (Info.Scale.Prediction.D F R half))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Prediction.width_limit",
        "module": "Information.Prediction",
        "type": "Info.Scale.Prediction.width_limit : ∀ (F : Info.Scale.Prediction.Family) (R : ℝ),\n  Filter.Tendsto (fun η => Filter.limsup (Info.Scale.Prediction.width F R η) Filter.atTop) (nhdsWithin 0 (Set.Ioi 0))\n    (nhds (2 * Info.Scale.Prediction.D F R true))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Prediction.band",
        "module": "Information.BudgetUpper",
        "type": "@Info.Scale.Prediction.band : ∀ {A : Info.Scale.SeriesChan} {R η : ℝ},\n  0 ≤ R →\n    0 < η →\n      Info.Scale.FirstEquiv A (Info.Scale.ref R) →\n        ∀ {δ : ℝ},\n          0 < δ →\n            ∀ᶠ (n : ℕ) in Filter.atTop,\n              ∀ (f : Info.Scale.Test),\n                Info.Scale.Prediction.L f (Info.Scale.Prediction.m R n - Info.Scale.Prediction.m η n) - δ ≤\n                    Info.Scale.eval (A n) f ∧\n                  Info.Scale.eval (A n) f ≤\n                    Info.Scale.Prediction.L f (Info.Scale.Prediction.m R n + Info.Scale.Prediction.m η n) + δ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Prediction.fill",
        "module": "Information.BudgetLower",
        "type": "@Info.Scale.Prediction.fill : ∀ {R : ℝ} {u : ℕ → ℕ},\n  StrictMono u →\n    ∀ (k : ℕ → ℕ),\n      (∀ (i : ℕ),\n          Info.Scale.Prediction.m R (u i) - Info.Scale.Prediction.m (Info.Scale.Prediction.step i) (u i) ≤ k i ∧\n            k i ≤ Info.Scale.Prediction.m R (u i) + Info.Scale.Prediction.m (Info.Scale.Prediction.step i) (u i)) →\n        ∃ A, Info.Scale.FirstEquiv A (Info.Scale.ref R) ∧ ∀ (i : ℕ), A (u i) = Info.Scale.J (Info.Scale.powTwo (k i))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L10",
    "title": "From a law of optima to one guess",
    "zh": "从最优值分布到一次猜测",
    "page": 52,
    "file": "sections/capacity.tex",
    "start": 160,
    "end": 166,
    "label": "lem:score-transfer",
    "note": "保留原文模连续度及有限长度常数。退化处分母为零时取均匀先验。通过逐输出最优解码证明与 H 同义。",
    "decls": [
      {
        "name": "Info.Scale.Score.score_transfer",
        "module": "Information.ScoreGuess",
        "type": "@Info.Scale.Score.score_transfer : ∀ {f : ℝ → ℝ} {n : ℕ} (A : Info.Scale.Chan) (hf : Info.Scale.Score.Shape f),\n  0 < n →\n    ∀ {b : ℕ},\n      0 < b →\n        0 ≤\n            (Info.Scale.Score.mean A fun k => f (Info.Scale.Score.X n k)) -\n              f (Info.Scale.Score.endZ n) * Info.Scale.Score.S A hf n ∧\n          (Info.Scale.Score.mean A fun k => f (Info.Scale.Score.X n k)) -\n              f (Info.Scale.Score.endZ n) * Info.Scale.Score.S A hf n ≤\n            Info.Scale.Score.omegaF f (↑b / ↑n) + f (Info.Scale.Score.endZ n) * (↑(n ^ 2) - 1) / 2 ^ b",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.prior",
        "module": "Information.ScoreGuess",
        "type": "@Info.Scale.Score.prior : {f : ℝ → ℝ} →\n  Info.Scale.Score.Shape f → (n : ℕ) → [inst : NeZero n] → Info.Law (Info.Scale.Block (n ^ 2))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.scaled",
        "module": "Information.ScoreGuess",
        "type": "@Info.Scale.Score.scaled : ∀ {f : ℝ → ℝ} {n : ℕ} (A : Info.Scale.Chan) (hf : Info.Scale.Score.Shape f),\n  0 < n →\n    f (Info.Scale.Score.endZ n) * Info.Scale.Score.S A hf n = Info.Scale.hidden A (n ^ 2) (Info.Scale.Score.weight f n)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.hidden_value",
        "module": "Information.ScoreGuess",
        "type": "Info.Scale.Score.hidden_value : ∀ (A : Info.Scale.Chan) (N : ℕ) [inst : NeZero N] (w : ℕ → ℝ),\n  Info.Scale.hidden A N w = Info.Scale.value A (Info.Scale.Score.reward N w)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.hide_level",
        "module": "Information.RankHide",
        "type": "Info.Scale.hide_level : ∀ (A : Info.Scale.Chan) (N b : ℕ) (w : ℕ → ℝ),\n  0 < N →\n    0 < b →\n      (∀ i < N, 0 ≤ w i) →\n        Info.Scale.hidden A N w ≤ ∑ i ∈ Finset.range N, w i * Info.Scale.survival A (i + 1) ∧\n          ∑ i ∈ Finset.range N, w i * Info.Scale.survival A (i + 1 + b) -\n              (∑ i ∈ Finset.range N, w i) * (↑N - 1) / 2 ^ b ≤\n            Info.Scale.hidden A N w",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.reveal",
        "module": "Information.ScoreLaw",
        "type": "@Info.Scale.Score.reveal : ∀ {f : ℝ → ℝ} (A : Info.Scale.Chan),\n  Info.Scale.Score.Shape f →\n    ∀ (n b : ℕ),\n      (Info.Scale.Score.mean A fun k => f (Info.Scale.Score.X n (k - b))) =\n        ∑ i ∈ Finset.range (n ^ 2), Info.Scale.Score.weight f n i * Info.Scale.survival A (i + 1 + b)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.omegaF",
        "module": "Information.ScoreLaw",
        "type": "Info.Scale.Score.omegaF : (ℝ → ℝ) → ℝ → ℝ",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T10",
    "title": "Two guessing scores are necessary and sufficient",
    "zh": "两项猜测成绩的必要性与充分性",
    "page": 52,
    "file": "sections/capacity.tex",
    "start": 206,
    "end": 217,
    "label": "thm:two-scores",
    "note": "阈值浓度由一阶替代双向给出。任意固定实收益矩阵序列与任意正率都构造同分且任何率不可逆的序列。恢复含零率。",
    "decls": [
      {
        "name": "Info.Scale.Score.two_scores",
        "module": "Information.ScoreVariance",
        "type": "Info.Scale.Score.two_scores : ∀ (A : Info.Scale.SeriesChan) {R : ℝ},\n  0 ≤ R →\n    (Info.Scale.FirstEquiv A (Info.Scale.ref R) ↔\n      Filter.Tendsto (fun n => Info.Scale.Score.S (A n) Info.Scale.Score.linear n) Filter.atTop\n          (nhds (Info.Scale.Score.a R)) ∧\n        Filter.Tendsto\n          (fun n =>\n            Info.Scale.Score.S (A n) Info.Scale.Score.square n - Info.Scale.Score.S (A n) Info.Scale.Score.linear n ^ 2)\n          Filter.atTop (nhds 0))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.one_insufficient",
        "module": "Information.ScoreLower",
        "type": "@Info.Scale.Score.one_insufficient : ∀ {r : ℝ},\n  0 < r →\n    ∀ {X U : ℕ → Type} [inst : (n : ℕ) → Fintype (X n)] [inst_1 : (n : ℕ) → Fintype (U n)]\n      [inst_2 : ∀ (n : ℕ), Nonempty (U n)] (F : (n : ℕ) → X n → U n → ℝ),\n      ∃ A,\n        (∀ (n : ℕ), Info.Scale.value (A n) (F n) = Info.Scale.value (Info.Scale.ref r n) (F n)) ∧\n          ∀ (s : ℝ), 0 ≤ s → ¬Info.Scale.FirstEquiv A (Info.Scale.ref s)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.unknown",
        "module": "Information.ScoreWindow",
        "type": "Info.Scale.Score.unknown : ∀ (A : Info.Scale.SeriesChan) {r : ℝ},\n  0 ≤ r →\n    r < 1 →\n      (Info.Scale.reversibleAt A (Info.Scale.Score.back r) ↔\n        Filter.Tendsto (fun n => Info.Scale.Score.S (A n) Info.Scale.Score.linear n) Filter.atTop (nhds r) ∧\n          Filter.Tendsto (fun n => Info.Scale.Score.S (A n) Info.Scale.Score.square n) Filter.atTop (nhds (r ^ 2)))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.recover",
        "module": "Information.ScoreTransform",
        "type": "@Info.Scale.Score.recover : ∀ {R : ℝ}, 0 ≤ R → Info.Scale.Score.back (Info.Scale.Score.a R) = R",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.first_zero",
        "module": "Information.ScoreWindow",
        "type": "Info.Scale.Score.first_zero : ∀ (A : Info.Scale.SeriesChan),\n  Info.Scale.FirstEquiv A (Info.Scale.ref 0) ↔\n    Filter.Tendsto (fun n => Info.Scale.Score.S (A n) Info.Scale.Score.linear n) Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.score_window",
        "module": "Information.ScoreWindow",
        "type": "Info.Scale.Score.score_window : ∀ (A : Info.Scale.Chan) {n k l b : ℕ} {r : ℝ},\n  0 ≤ r →\n    0 < b →\n      k ≤ l →\n        l < n ^ 2 →\n          r < Info.Scale.Score.z n (l + 1) →\n            (0 < k → Info.Scale.Score.z n (k - 1) < r) →\n              Info.Scale.Score.distWindow n k l r ^ 2 * Info.Scale.windowErr A k l ≤ Info.Scale.Score.mse A n r ∧\n                Info.Scale.Score.mse A n r ≤\n                  Info.Scale.Score.endZ n ^ 2 * Info.Scale.Score.S A Info.Scale.Score.square n -\n                        2 * r * Info.Scale.Score.endZ n * Info.Scale.Score.S A Info.Scale.Score.linear n +\n                      r ^ 2 +\n                    Info.Scale.Score.epsilon n b",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.moments",
        "module": "Information.ScoreMoment",
        "type": "Info.Scale.Score.moments : ∀ (A : Info.Scale.Chan) {n b : ℕ},\n  0 < n →\n    0 < b →\n      Info.Scale.Score.m1 A n - Info.Scale.Score.endZ n * Info.Scale.Score.S A Info.Scale.Score.linear n ∈\n          Set.Icc 0 (Info.Scale.Score.epsilon n b) ∧\n        Info.Scale.Score.m2 A n - Info.Scale.Score.endZ n ^ 2 * Info.Scale.Score.S A Info.Scale.Score.square n ∈\n          Set.Icc 0 (Info.Scale.Score.epsilon n b)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.eps_limit",
        "module": "Information.ScoreLimits",
        "type": "Info.Scale.Score.eps_limit : Filter.Tendsto (fun n => Info.Scale.Score.epsilon n (Info.Scale.Score.shift n))\n  Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.denom_pos",
        "module": "Information.ScoreMoment",
        "type": "@Info.Scale.Score.denom_pos : ∀ {f : ℝ → ℝ},\n  Info.Scale.Score.Shape f → ∀ᶠ (n : ℕ) in Filter.atTop, 0 < f (Info.Scale.Score.endZ n)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Score.unknown_detector",
        "module": "Information.ScoreLowerCheck",
        "type": "Info.Scale.Score.unknown_detector : ∀ (A : Info.Scale.SeriesChan),\n  (∃ R, Info.Scale.reversibleAt A R) ↔\n    ∃ r < 1,\n      Filter.Tendsto (fun n => Info.Scale.Score.S (A n) Info.Scale.Score.linear n) Filter.atTop (nhds r) ∧\n        Filter.Tendsto\n          (fun n =>\n            Info.Scale.Score.S (A n) Info.Scale.Score.square n - Info.Scale.Score.S (A n) Info.Scale.Score.linear n ^ 2)\n          Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P14",
    "title": "A uniform change of order",
    "zh": "阶数变换的一致界",
    "page": 54,
    "file": "sections/capacity.tex",
    "start": 307,
    "end": 313,
    "label": "prop:moving",
    "note": "重复标签按输入聚合，含零阶偏移，所有 t 小于正块长。显式谐和数误差趋于零。",
    "decls": [
      {
        "name": "Info.Rank.moving",
        "module": "Information.RankMoving",
        "type": "Info.Rank.moving : ∀ (A : Info.Scale.Chan) (K t : ℝ) {n : ℕ},\n  0 < n →\n    t < ↑n →\n      0 ≤ Info.Scale.Gamma A K t n - Info.Scale.Chat A (Info.Scale.words K n) (↑n / (↑n - t)) / ↑n ∧\n        Info.Scale.Gamma A K t n - Info.Scale.Chat A (Info.Scale.words K n) (↑n / (↑n - t)) / ↑n ≤\n          Info.bits (Info.Rank.h ↑(Info.Scale.words K n)) / ↑n",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.moving_fixed",
        "module": "Information.RankMoving",
        "type": "@Info.Rank.moving_fixed : ∀ {M : ℕ+} (A : Info.Scale.Chan) (e : Fin ↑M → A.X) {n : ℕ} {t : ℝ},\n  0 < n →\n    t < ↑n →\n      0 ≤ Info.Scale.objective A n e t - Info.Scale.Ip A (Info.Scale.induced A e) (↑n / (↑n - t)) / ↑n ∧\n        Info.Scale.objective A n e t - Info.Scale.Ip A (Info.Scale.induced A e) (↑n / (↑n - t)) / ↑n ≤\n          Info.bits (Info.Rank.h ↑M) / ↑n",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.harm_words_le",
        "module": "Information.RankMoving",
        "type": "@Info.Rank.harm_words_le : ∀ {K : ℝ}, 0 ≤ K → ∀ {n : ℕ}, 0 < n → Info.Rank.h ↑(Info.Scale.words K n) ≤ (K + 2) * ↑n",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Rank.moving_error",
        "module": "Information.RankMoving",
        "type": "@Info.Rank.moving_error : ∀ {K : ℝ},\n  0 ≤ K → Filter.Tendsto (fun n => Info.bits (Info.Rank.h ↑(Info.Scale.words K n)) / ↑n) Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T11",
    "title": "A guessing criterion for reversibility",
    "zh": "可逆性的猜测判据",
    "page": 54,
    "file": "sections/capacity.tex",
    "start": 332,
    "end": 350,
    "label": "thm:criterion",
    "note": "先取块长极限再取偏移极限，速率可无穷。任意无界正实集合，任一固定测试偏移上的任意近优编码器，含零速率。",
    "decls": [
      {
        "name": "Info.Scale.criterion",
        "module": "Information.Criterion",
        "type": "@Info.Scale.criterion : ∀ {K R : ℝ} {T : Set ℝ} (A : Info.Scale.SeriesChan),\n  0 ≤ R →\n    R < K →\n      (∀ t ∈ T, 0 < t) →\n        (∀ (x : ℝ), ∃ t ∈ T, x < t) →\n          (Info.Scale.FirstEquiv A (Info.Scale.ref R) ↔ Info.Scale.Tests A K R T) ∧\n            (Info.Scale.Tests A K R T ↔ Info.Scale.Orders A K R T) ∧\n              (Info.Scale.Tests A K R T →\n                ∀ t ∈ T,\n                  ∀ (e : Info.Scale.Codes A K), Info.Scale.nearOptimal A K t e → Info.Scale.codeConcentrates A K R e)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.upper_end",
        "module": "Information.Ends",
        "type": "@Info.Scale.upper_end : ∀ {K : ℝ} (A : Info.Scale.SeriesChan),\n  0 < K →\n    Filter.Tendsto (fun t => Filter.limsup (Info.Scale.curve A K t) Filter.atTop) Filter.atTop\n      (nhds (Info.Scale.clip K (Info.Scale.Csim A)))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.lower_end",
        "module": "Information.Ends",
        "type": "@Info.Scale.lower_end : ∀ {K : ℝ} (A : Info.Scale.SeriesChan),\n  0 < K →\n    Filter.Tendsto (fun t => Filter.liminf (Info.Scale.curve A K (-t)) Filter.atTop) Filter.atTop\n      (nhds (Info.Scale.clip K (Info.Scale.Ctx A)))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.clip_spec",
        "module": "Information.Ends",
        "type": "@Info.Scale.clip_spec : ∀ {K : ℝ} {c : EReal},\n  0 < K → 0 ≤ c → 0 ≤ Info.Scale.clip K c ∧ Info.Scale.clip K c ≤ K ∧ ↑(Info.Scale.clip K c) = min (↑K) c",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.split_moment",
        "module": "Information.OptimalOffset",
        "type": "@Info.Scale.split_moment : ∀ {K r s t : ℝ} (A : Info.Scale.Chan) (n : ℕ),\n  0 < t →\n    ∀ (e : Fin ↑(Info.Scale.words K n) → A.X),\n      r < s →\n        Info.Scale.moment A n e t + (2 ^ (t * s) - 2 ^ (t * r)) * (1 - Info.Scale.atRate A n e r) ≤\n          2 ^ (t * s) + 2 ^ (t * Info.Scale.Kround K n) * Info.Scale.threshold A K s n",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.encoder_concentration",
        "module": "Information.OptimalOffset",
        "type": "@Info.Scale.encoder_concentration : ∀ {A : Info.Scale.SeriesChan} {K t R : ℝ},\n  0 ≤ R →\n    R < K →\n      0 < t →\n        ∀ (e : Info.Scale.Codes A K),\n          Info.Scale.Csim A = ↑R →\n            Filter.Tendsto (fun n => Info.Scale.objective (A n) n (e n) t) Filter.atTop (nhds R) →\n              Info.Scale.codeConcentrates A K R e",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.first_of_moving",
        "module": "Information.Criterion",
        "type": "@Info.Scale.first_of_moving : ∀ {A : Info.Scale.SeriesChan} {K R : ℝ},\n  0 ≤ R →\n    R < K →\n      (∀ (t : ℝ),\n          0 < t →\n            Filter.Tendsto (fun n => Info.Scale.Chat (A n) (Info.Scale.words K n) (↑n / (↑n - t)) / ↑n) Filter.atTop\n              (nhds R)) →\n        Info.Scale.FirstEquiv A (Info.Scale.ref R)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "L11",
    "title": "Direct sums, products and rounding",
    "zh": "直和、乘积与取整",
    "page": 55,
    "file": "sections/capacity.tex",
    "start": 405,
    "end": 418,
    "label": "lem:products",
    "note": "任意正阶，含一阶。输入分布不限支撑，取整需严格标签数条件，极限在 p 趋于 1 时成立。",
    "decls": [
      {
        "name": "Info.Scale.products",
        "module": "Information.ScaleRounding",
        "type": "Info.Scale.products : ∀ (A : Info.Scale.Chan) (M : ℕ+) {p : ℝ} (B : Info.Scale.Chan) (m : ℕ+),\n  0 < p →\n    Info.Scale.Dp (Info.Scale.J m) p = ↑↑m ∧\n      Info.Scale.Dp (Info.Scale.plus A B) p = Info.Scale.Dp A p + Info.Scale.Dp B p ∧\n        Info.Scale.Dp (Info.Scale.times A B) p = Info.Scale.Dp A p * Info.Scale.Dp B p ∧\n          (1 < p →\n              Fintype.card A.X < ↑M →\n                0 ≤ Info.Scale.Cp A p - Info.Scale.Chat A M p ∧\n                  Info.Scale.Cp A p - Info.Scale.Chat A M p ≤ -Info.bits (1 - ↑(Fintype.card A.X) / ↑↑M) / (p - 1)) ∧\n            Filter.Tendsto (Info.Scale.Cp A) (nhds 1) (nhds (sSup (Set.range (Info.Scale.mutualInfo A))))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Dp_ref",
        "module": "Information.ScaleDirect",
        "type": "@Info.Scale.Dp_ref : ∀ {p : ℝ} (m : ℕ+), 0 < p → Info.Scale.Dp (Info.Scale.J m) p = ↑↑m",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Dp_direct",
        "module": "Information.ScaleDirect",
        "type": "@Info.Scale.Dp_direct : ∀ {p : ℝ} (A B : Info.Scale.Chan),\n  0 < p → Info.Scale.Dp (Info.Scale.plus A B) p = Info.Scale.Dp A p + Info.Scale.Dp B p",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Dp_product",
        "module": "Information.ScaleProduct",
        "type": "Info.Scale.Dp_product : ∀ (A B : Info.Scale.Chan) {p : ℝ},\n  0 < p → Info.Scale.Dp (Info.Scale.times A B) p = Info.Scale.Dp A p * Info.Scale.Dp B p",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.rounded_gap",
        "module": "Information.ScaleRounding",
        "type": "Info.Scale.rounded_gap : ∀ (A : Info.Scale.Chan) (M : ℕ+) {p : ℝ},\n  1 < p →\n    Fintype.card A.X < ↑M →\n      0 ≤ Info.Scale.Cp A p - Info.Scale.Chat A M p ∧\n        Info.Scale.Cp A p - Info.Scale.Chat A M p ≤ -Info.bits (1 - ↑(Fintype.card A.X) / ↑↑M) / (p - 1)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.cap_one",
        "module": "Information.ScaleContinuous",
        "type": "Info.Scale.cap_one : ∀ (A : Info.Scale.Chan),\n  Filter.Tendsto (Info.Scale.Cp A) (nhds 1) (nhds (sSup (Set.range (Info.Scale.mutualInfo A))))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.at_cap",
        "module": "Information.ScaleContinuous",
        "type": "Info.Scale.at_cap : ∀ (A : Info.Scale.Chan) {q : ℝ}, 0 < q → ∃ P, Info.Scale.Ip A P q = Info.Scale.Cp A q",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C8",
    "title": "Transmission and simulation of a memoryless channel",
    "zh": "无记忆信道的传输与模拟",
    "page": 56,
    "file": "sections/capacity.tex",
    "start": 455,
    "end": 467,
    "label": "cor:shannon",
    "note": "有限信道逐次独立使用，一阶等价外另证严格上下侧任意码的结论。平均传输成功与最坏行模拟误差分开。",
    "decls": [
      {
        "name": "Info.Scale.shannon",
        "module": "Information.ScaleShannon",
        "type": "Info.Scale.shannon : ∀ (W : Info.Scale.Chan),\n  IsGreatest (Set.range (Info.Scale.mutualInfo W)) (Info.Scale.capacity W) ∧\n    Info.Scale.Ctx (Info.Scale.iid W) = ↑(Info.Scale.capacity W) ∧\n      Info.Scale.Csim (Info.Scale.iid W) = ↑(Info.Scale.capacity W) ∧\n        ∀ (m : ℕ → ℕ+),\n          (Info.Scale.Below m (Info.Scale.capacity W) →\n              Info.Scale.tx (Info.Scale.iid W) m ∧\n                Filter.Tendsto (fun n => Info.Scale.simErr (Info.Scale.iid W n) (m n)) Filter.atTop (nhds 1)) ∧\n            (Info.Scale.Above m (Info.Scale.capacity W) →\n              Filter.Tendsto (fun n => Info.Scale.pm (Info.Scale.iid W n) (m n)) Filter.atTop (nhds 0) ∧\n                Info.Scale.simulate (Info.Scale.iid W) m)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.strict_code",
        "module": "Information.ScaleShannon",
        "type": "@Info.Scale.strict_code : ∀ {m : ℕ → ℕ+} {R : ℝ} {A : Info.Scale.SeriesChan},\n  0 ≤ R →\n    Info.Scale.FirstEquiv A (Info.Scale.ref R) →\n      Info.Scale.Above m R →\n        ∀ (e : (n : ℕ) → Fin ↑(m n) → (A n).X) (d : (n : ℕ) → (A n).Y → Fin ↑(m n)),\n          Filter.Tendsto (fun n => Info.Scale.hit (A n) (m n) (e n) (d n)) Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.good_codes",
        "module": "Information.ScaleShannon",
        "type": "@Info.Scale.good_codes : ∀ {m : ℕ → ℕ+} {R : ℝ} {A : Info.Scale.SeriesChan},\n  0 ≤ R →\n    Info.Scale.FirstEquiv A (Info.Scale.ref R) →\n      Info.Scale.Below m R →\n        ∃ e d, Filter.Tendsto (fun n => 1 - Info.Scale.hit (A n) (m n) (e n) (d n)) Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.capacity_order",
        "module": "Information.ScaleShannon",
        "type": "Info.Scale.capacity_order : ∀ (W V : Info.Scale.Chan),\n  Info.Scale.First (Info.Scale.iid W) (Info.Scale.iid V) ↔ Info.Scale.capacity V ≤ Info.Scale.capacity W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.iid_first",
        "module": "Information.ScaleMemoryless",
        "type": "Info.Scale.iid_first : ∀ (A : Info.Scale.Chan),\n  Info.Scale.FirstEquiv (Info.Scale.iid A) (Info.Scale.ref (Info.Scale.capacity A))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Below",
        "module": "Information.ScaleShannon",
        "type": "Info.Scale.Below : (ℕ → ℕ+) → ℝ → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.Above",
        "module": "Information.ScaleShannon",
        "type": "Info.Scale.Above : (ℕ → ℕ+) → ℝ → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "T12",
    "title": "The attainable interval",
    "zh": "可达区间",
    "page": 58,
    "file": "sections/conclusion.tex",
    "start": 69,
    "end": 75,
    "label": "thm:attainable-interval",
    "note": "从实际编解码到两侧覆盖界、步长、含端点的收敛和每块正预算。另证与速率一的标尺和四点信道序列双向替代。",
    "decls": [
      {
        "name": "Info.Block.success",
        "module": "Information.Cover",
        "type": "Info.Block.success : ∀ (n m : ℕ),\n  0 < m →\n    (∃ e d, Info.Block.win e d = Info.Block.S n m) ∧\n      ∀ (R : Type) [inst : Fintype R] (p : Info.Law R) (e : R → Info.Block.X n → Fin m)\n        (d : R → Fin m → Info.Block.Y n), ∑ r, p.p r * Info.Block.win (e r) (d r) ≤ Info.Block.S n m",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.lower",
        "module": "Information.Cover",
        "type": "Info.Block.lower : ∀ (n m : ℕ), 1 - (1 - Info.Block.stepSize n) ^ m ≤ Info.Block.S n m",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.upper",
        "module": "Information.Cover",
        "type": "Info.Block.upper : ∀ (n m : ℕ), Info.Block.S n m ≤ ↑m * Info.Block.stepSize n",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.step",
        "module": "Information.Cover",
        "type": "Info.Block.step : ∀ (n m : ℕ),\n  Info.Block.S n m ≤ Info.Block.S n (m + 1) ∧ Info.Block.S n (m + 1) ≤ Info.Block.S n m + Info.Block.stepSize n",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.W_product",
        "module": "Information.BlockOrbit",
        "type": "@Info.Block.W_product : ∀ {n : ℕ} (x : Info.Block.X n) (y : Info.Block.Y n),\n  (Info.Block.W n x).p y = ∏ i, (Info.four (x i)).p (y i)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.simulation",
        "module": "Information.BlockOrbit",
        "type": "Info.Block.simulation : ∀ (n m : ℕ), 0 < m → Info.loss 1 (Info.idChan (Fin m)) (Info.Block.W n) = 1 - Info.Block.S n m",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.attainable_interval",
        "module": "Information.Interval",
        "type": "Info.Block.attainable_interval : ∀ (h : ℕ → ℕ),\n  Filter.Tendsto h Filter.atTop Filter.atTop →\n    Filter.Tendsto (fun n => ↑(h n) / ↑n) Filter.atTop (nhds 0) →\n      ∀ a ∈ Set.Icc 0 1,\n        ∃ M,\n          (∀ (n : ℕ), 0 < M n ∧ 2 ^ n ≤ M n * 2 ^ h n ∧ M n ≤ 2 ^ (n + h n)) ∧\n            Filter.Tendsto (fun n => Info.Block.S n (M n)) Filter.atTop (nhds a)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.interval_and_rate",
        "module": "Information.FirstInterval",
        "type": "Info.Block.interval_and_rate : ∀ (h : ℕ → ℕ),\n  Filter.Tendsto h Filter.atTop Filter.atTop →\n    Filter.Tendsto (fun n => ↑(h n) / ↑n) Filter.atTop (nhds 0) →\n      ∀ α ∈ Set.Icc 0 1,\n        ∃ M,\n          (∀ (n : ℕ), 2 ^ n ≤ ↑(M n) * 2 ^ h n ∧ ↑(M n) ≤ 2 ^ (n + h n)) ∧\n            Filter.Tendsto (fun n => Info.Block.S n ↑(M n)) Filter.atTop (nhds α) ∧\n              Info.Scale.FirstEquiv (Info.Block.links M) (Info.Scale.ref 1) ∧\n                Info.Scale.FirstEquiv (Info.Block.links M) Info.Block.channel ∧\n                  ∀ (g : Info.Scale.SeriesChan → ℝ),\n                    (∀ (A B : Info.Scale.SeriesChan), Info.Scale.First A B → g B ≤ g A) →\n                      g (Info.Scale.ref 1) = 1 → g (Info.Block.links M) = 1 ∧ g Info.Block.channel = 1",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.interval_domain",
        "module": "Information.ScaleCross",
        "type": "Info.Block.interval_domain : ∀ (h : ℕ → ℕ),\n  Filter.Tendsto h Filter.atTop Filter.atTop →\n    Filter.Tendsto (fun n => ↑(h n) / ↑n) Filter.atTop (nhds 0) →\n      ∀ α ∈ Set.Icc 0 1,\n        ∃ M,\n          (∀ (n : ℕ), 2 ^ n ≤ ↑(M n) * 2 ^ h n ∧ ↑(M n) ≤ 2 ^ (n + h n)) ∧\n            Filter.Tendsto (fun n => Info.Block.S n ↑(M n)) Filter.atTop (nhds α) ∧\n              Info.Scale.FirstEquiv (Info.Block.links M) (Info.Scale.ref 1) ∧\n                Info.Scale.FirstEquiv (Info.Block.links M) Info.Block.channel ∧\n                  ∀ (D : Info.Scale.Domain) (g : D.Obj → ℝ),\n                    D.rulers.Cal g →\n                      (∀ (hl : Info.Block.links M ∈ D.members), g { A := Info.Block.links M, mem := hl } = 1) ∧\n                        ∀ (hc : Info.Block.channel ∈ D.members), g { A := Info.Block.channel, mem := hc } = 1",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Block.both_rates",
        "module": "Information.BlockEndpoints",
        "type": "Info.Block.both_rates : Info.Scale.Ctx Info.Block.channel = 1 ∧ Info.Scale.Csim Info.Block.channel = 1",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C9",
    "title": "Recovery of all insertion prices",
    "zh": "恢复所有插入价格",
    "page": 61,
    "file": "sections/app_measurement.tex",
    "start": 146,
    "end": 155,
    "label": "cor:prices",
    "note": "粗观测为细观测的函数，联合秩共享辅助。面积采用底二对数价格坐标。",
    "decls": [
      {
        "name": "Info.Agg.insertion_prices",
        "module": "Information.AggSupport",
        "type": "@Info.Agg.insertion_prices : ∀ {Ω A Y Z : Type} [inst : Fintype Ω] (p : Info.Rank.Law Ω) (X : Ω → A) (W : Ω → Y)\n  (f : Y → Z) (y : Info.Rank.Values W) (s : ℝ) (hs : 0 < s),\n  Info.Agg.C (Info.Agg.jobs p X W f y ++ [Info.Agg.unitJob s (LT.lt.le hs)]) - Info.Agg.C (Info.Agg.jobs p X W f y) -\n      s =\n    Info.Agg.estimate (Info.Rank.post p X W y) (Info.Agg.truth p X W f y) s",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.recovery",
        "module": "Information.AggRecovery",
        "type": "@Info.Agg.recovery : ∀ {Ω A Y Z : Type} [inst : Fintype Ω] {p : Info.Rank.Law Ω} {X : Ω → A} {W : Ω → Y} {f : Y → Z}\n  (s : (n : ℕ) → Info.Rank.Orders p X (f ∘ W) (n + 1)) (t : (n : ℕ) → Info.Rank.Orders p X W (n + 1)),\n  Filter.Tendsto\n      (fun n =>\n        (Info.Rank.obs p X W).mean fun y =>\n          Info.Agg.area (Info.Agg.approxL (Nat.succ_pos n) (s n) (t n) y) (Info.Agg.L p X W f y))\n      Filter.atTop (nhds 0) ∧\n    Filter.Tendsto\n      (fun n =>\n        (Info.Rank.obs p X W).mean fun y =>\n          Info.Agg.uniformError (Info.Agg.approxL (Nat.succ_pos n) (s n) (t n) y) (Info.Agg.L p X W f y))\n      Filter.atTop (nhds 0)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.mean_area",
        "module": "Information.AggArea",
        "type": "@Info.Agg.mean_area : ∀ {Ω : Type} [inst : Fintype Ω] {A Y Z : Type} (p : Info.Rank.Law Ω) (X : Ω → A) (W : Ω → Y)\n  (f : Y → Z),\n  ((Info.Rank.obs p X W).mean fun y => Info.Agg.area (fun s => min 1 s) (Info.Agg.L p X W f y)) =\n    Info.Rank.H p X (f ∘ W) - Info.Rank.H p X W",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Agg.isometry",
        "module": "Information.AggPrice",
        "type": "Info.Agg.isometry : ∀ (u v : ℝ), ∫ (t : ℝ), |Info.Agg.psi (2 ^ t) v - Info.Agg.psi (2 ^ t) u| = |u - v|",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C10",
    "title": "A finite boundary test",
    "zh": "有限边界检验",
    "page": 64,
    "file": "sections/app_observations.tex",
    "start": 171,
    "end": 178,
    "label": "cor:hellinger-boundary",
    "note": "直接从 P6 的单次稀释假设到每个坐标和有限探针的边界双向判据。",
    "decls": [
      {
        "name": "Info.Obs.boundary_test",
        "module": "Information.AggDilution",
        "type": "@Info.Obs.boundary_test : ∀ {X : Type} [inst : Fintype X] {F : Info.Bayes.Exp X → ℝ} [inst_1 : Nonempty X] {q : ℝ}\n  {hq : q ∈ Set.Icc 0 1},\n  Info.Obs.Score F →\n    0 < q →\n      q < 1 →\n        Info.Obs.Dilution F q hq →\n          ∃! p,\n            Info.Obs.represents F p ∧\n              (∀ (x : X),\n                  p.t.p x =\n                    -Real.logb 2\n                        (F\n                          (Info.Obs.probe x (1 / 2)\n                            (Mathlib.Meta.NormNum.isRat_le_true\n                              (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))\n                              (Mathlib.Meta.NormNum.isRat_div\n                                (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)\n                                  (Mathlib.Meta.NormNum.IsNat.to_isRat\n                                    (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                                  (Mathlib.Meta.NormNum.isRat_inv_pos\n                                    (Mathlib.Meta.NormNum.IsNat.to_isRat\n                                      (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))\n                                  (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))\n                              (Eq.refl true))\n                            (Mathlib.Meta.NormNum.isRat_le_true\n                              (Mathlib.Meta.NormNum.isRat_div\n                                (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)\n                                  (Mathlib.Meta.NormNum.IsNat.to_isRat\n                                    (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                                  (Mathlib.Meta.NormNum.isRat_inv_pos\n                                    (Mathlib.Meta.NormNum.IsNat.to_isRat\n                                      (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))\n                                  (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))\n                              (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                              (Eq.refl true))))) ∧\n                ((∀ (P : Info.Bayes.Exp X), F P = Info.Rank.hell P.W p.t.p) ↔\n                  ∀ (x : X),\n                    F\n                          (Info.Obs.probe x (1 / 2)\n                            (Mathlib.Meta.NormNum.isRat_le_true\n                              (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))\n                              (Mathlib.Meta.NormNum.isRat_div\n                                (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)\n                                  (Mathlib.Meta.NormNum.IsNat.to_isRat\n                                    (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                                  (Mathlib.Meta.NormNum.isRat_inv_pos\n                                    (Mathlib.Meta.NormNum.IsNat.to_isRat\n                                      (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))\n                                  (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))\n                              (Eq.refl true))\n                            (Mathlib.Meta.NormNum.isRat_le_true\n                              (Mathlib.Meta.NormNum.isRat_div\n                                (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)\n                                  (Mathlib.Meta.NormNum.IsNat.to_isRat\n                                    (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                                  (Mathlib.Meta.NormNum.isRat_inv_pos\n                                    (Mathlib.Meta.NormNum.IsNat.to_isRat\n                                      (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))\n                                  (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))\n                              (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                              (Eq.refl true))) =\n                        1 →\n                      F (Info.Obs.probe x 0 le_rfl zero_le_one) = 1)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.probe_recover",
        "module": "Information.AggBoundary",
        "type": "@Info.Obs.probe_recover : ∀ {X : Type} [inst : Fintype X] {F : Info.Bayes.Exp X → ℝ} {p : Info.Obs.Param X},\n  Info.Obs.represents F p →\n    ∀ (x : X),\n      p.t.p x =\n        -Real.logb 2\n            (F\n              (Info.Obs.probe x (1 / 2)\n                (Mathlib.Meta.NormNum.isRat_le_true\n                  (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))\n                  (Mathlib.Meta.NormNum.isRat_div\n                    (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)\n                      (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                      (Mathlib.Meta.NormNum.isRat_inv_pos\n                        (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))\n                      (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))\n                  (Eq.refl true))\n                (Mathlib.Meta.NormNum.isRat_le_true\n                  (Mathlib.Meta.NormNum.isRat_div\n                    (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)\n                      (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                      (Mathlib.Meta.NormNum.isRat_inv_pos\n                        (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))\n                      (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))\n                  (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                  (Eq.refl true))))",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Obs.finite_boundary",
        "module": "Information.AggBoundary",
        "type": "@Info.Obs.finite_boundary : ∀ {X : Type} [inst : Fintype X] {F : Info.Bayes.Exp X → ℝ} {p : Info.Obs.Param X},\n  Info.Obs.represents F p →\n    ((∀ (P : Info.Bayes.Exp X), F P = Info.Rank.hell P.W p.t.p) ↔\n      ∀ (x : X),\n        F\n              (Info.Obs.probe x (1 / 2)\n                (Mathlib.Meta.NormNum.isRat_le_true\n                  (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero))\n                  (Mathlib.Meta.NormNum.isRat_div\n                    (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)\n                      (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                      (Mathlib.Meta.NormNum.isRat_inv_pos\n                        (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))\n                      (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))\n                  (Eq.refl true))\n                (Mathlib.Meta.NormNum.isRat_le_true\n                  (Mathlib.Meta.NormNum.isRat_div\n                    (Mathlib.Meta.NormNum.isRat_mul (Eq.refl HMul.hMul)\n                      (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                      (Mathlib.Meta.NormNum.isRat_inv_pos\n                        (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ (Eq.refl 2))))\n                      (Eq.refl ((Int.ofNat 1).mul (Int.ofNat 1))) (Eq.refl 2)))\n                  (Mathlib.Meta.NormNum.IsNat.to_isRat (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one))\n                  (Eq.refl true))) =\n            1 →\n          F (Info.Obs.probe x 0 le_rfl zero_le_one) = 1)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "E3",
    "title": "A bounded set of tests",
    "zh": "有界检验集",
    "page": 65,
    "file": "sections/app_limits.tex",
    "start": 44,
    "end": 78,
    "label": "ex:bounded",
    "note": "任意 0<R<K 和有限 T。区间内参数给出的两个分支，严格不同的速率及每个固定正偏移下极限。",
    "decls": [
      {
        "name": "Info.Scale.bounded_example",
        "module": "Information.ScaleBounded",
        "type": "@Info.Scale.bounded_example : ∀ {R T K : ℝ},\n  0 < R →\n    R < K →\n      0 < T →\n        ∃ S u,\n          ∃ (hu : u ∈ Set.Icc 0 1),\n            R < S ∧\n              S < min K (2 * R) ∧\n                0 < u ∧\n                  u ≤ (1 + 2 ^ (T * R))⁻¹ ∧\n                    Info.Scale.Ctx (Info.Scale.branchSeries R S u hu) = ↑R ∧\n                      Info.Scale.Csim (Info.Scale.branchSeries R S u hu) = ↑S ∧\n                        ∀ (t : ℝ),\n                          0 < t →\n                            t ≤ T →\n                              Filter.Tendsto (Info.Scale.curve (Info.Scale.branchSeries R S u hu) K t) Filter.atTop\n                                (nhds R)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.bounded_tests",
        "module": "Information.ScaleBounded",
        "type": "@Info.Scale.bounded_tests : ∀ {R S T K u : ℝ} (hu : u ∈ Set.Icc 0 1),\n  0 < R →\n    R < S →\n      S < min K (2 * R) →\n        0 < T →\n          0 < u →\n            u ≤ (1 + 2 ^ (T * R))⁻¹ →\n              Info.Scale.Ctx (Info.Scale.branchSeries R S u hu) = ↑R ∧\n                Info.Scale.Csim (Info.Scale.branchSeries R S u hu) = ↑S ∧\n                  ∀ (t : ℝ),\n                    0 < t →\n                      t ≤ T →\n                        Filter.Tendsto (Info.Scale.curve (Info.Scale.branchSeries R S u hu) K t) Filter.atTop (nhds R)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.branch_Gamma",
        "module": "Information.ScaleBounded",
        "type": "@Info.Scale.branch_Gamma : ∀ {R S T K t u : ℝ} {n : ℕ} (hu : u ∈ Set.Icc 0 1),\n  0 ≤ R →\n    R ≤ S →\n      S ≤ 2 * R →\n        S ≤ K →\n          u ≤ (1 + 2 ^ (T * R))⁻¹ →\n            0 < t →\n              t ≤ T →\n                t < ↑n →\n                  Info.Scale.rate (Info.Scale.labels R) n ≤\n                      Info.Scale.Gamma (Info.Scale.branchSeries R S u hu n) K t n ∧\n                    Info.Scale.Gamma (Info.Scale.branchSeries R S u hu n) K t n ≤\n                      R + (1 + Info.bits (Info.Rank.h ↑(Info.Scale.words K n))) / ↑n",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.branch_Dp",
        "module": "Information.ScaleBounded",
        "type": "@Info.Scale.branch_Dp : ∀ {R S t u : ℝ} {n : ℕ} (hu : u ∈ Set.Icc 0 1),\n  0 < t →\n    t < ↑n →\n      Info.Scale.Dp (Info.Scale.branchSeries R S u hu n) (↑n / (↑n - t)) =\n        ↑↑(Info.Scale.labels R n) + (1 + u * (2 ^ (t * Info.Scale.rate (Info.Scale.labels S) n) - 1)) ^ (↑n / t)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "E4",
    "title": "One diverging offset",
    "zh": "一个发散的偏移量",
    "page": 65,
    "file": "sections/app_limits.tex",
    "start": 80,
    "end": 88,
    "label": "ex:diverging",
    "note": "对任意趋于正无穷的序列证极限。有限长度界只要求当块偏移为正，包含 t 小于块长和次线性两种情形。",
    "decls": [
      {
        "name": "Info.Scale.diverging",
        "module": "Information.ScaleDiverging",
        "type": "@Info.Scale.diverging : ∀ {K : ℝ},\n  0 ≤ K →\n    ∀ {t : ℕ → ℝ},\n      Filter.Tendsto t Filter.atTop Filter.atTop →\n        Info.Scale.FirstEquiv (Info.Scale.rareSeries K t) (Info.Scale.ref 0) ∧\n          (∀ (n : ℕ),\n              0 < t n →\n                Info.Scale.Kround K n - 1 / √(t n) ≤ Info.Scale.Gamma (Info.Scale.rareSeries K t n) K (t n) n ∧\n                  Info.Scale.Gamma (Info.Scale.rareSeries K t n) K (t n) n ≤ Info.Scale.Kround K n) ∧\n            Filter.Tendsto (fun n => Info.Scale.Gamma (Info.Scale.rareSeries K t n) K (t n) n) Filter.atTop (nhds K)",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.rare_moment",
        "module": "Information.ScaleDiverging",
        "type": "Info.Scale.rare_moment : ∀ (K t : ℝ) (n : ℕ),\n  2 ^ (t * Info.Scale.Kround K n) * Info.Scale.rare t ≤\n    Info.Scale.moment (Info.Scale.erasing (Info.Scale.words K n) (Info.Scale.rare t) (Info.Scale.rare_prob t)) n id t",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.erasing_sim",
        "module": "Information.ScaleErasure",
        "type": "Info.Scale.erasing_sim : ∀ (m : ℕ+) {u : ℝ} (hu : u ∈ Set.Icc 0 1), Info.Scale.simErr (Info.Scale.erasing m u hu) 1 ≤ u",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "P15",
    "title": "Two tests of a code",
    "zh": "码的两种检验",
    "page": 66,
    "file": "sections/app_spectrum.tex",
    "start": 25,
    "end": 33,
    "label": "prop:dual-threshold-tests",
    "note": "同一先验下两种统计量的直接与反向界，另列进一取整的较强版本。",
    "decls": [
      {
        "name": "Info.Scale.two_tests",
        "module": "Information.ScaleSpectrumTest",
        "type": "Info.Scale.two_tests : ∀ (τ : Info.Scale.Tie),\n  Info.Scale.TestInequalities Info.Scale.likelihood ∧\n    Info.Scale.TestInequalities (Info.Scale.rankRatio τ) ∧\n      ∀ (A : Info.Scale.Chan) {t : ℝ},\n        1 < t → ∀ (m : ℕ+), Info.Scale.pm A m ≤ Info.Scale.bestTest (Info.Scale.rankRatio τ) A t + (↑⌈t⌉₊ - 1) / ↑↑m",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.TestInequalities",
        "module": "Information.ScaleSpectrumTest",
        "type": "Info.Scale.TestInequalities : Info.Scale.Stat → Prop",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  },
  {
    "id": "C11",
    "title": "Information spectra",
    "zh": "信息谱",
    "page": 67,
    "file": "sections/app_spectrum.tex",
    "start": 63,
    "end": 74,
    "label": "cor:spectrum",
    "note": "信息密度及实际名次各给发射、模拟两式，允许并列规则和随块长变化的先验。",
    "decls": [
      {
        "name": "Info.Scale.information_spectra",
        "module": "Information.ScaleSpectrumRates",
        "type": "Info.Scale.information_spectra : ∀ (A : Info.Scale.SeriesChan) (τ : Info.Scale.Tie),\n  Info.Scale.Ctx A = Info.Scale.lowSup Info.Scale.likelihood A ∧\n    Info.Scale.Csim A = Info.Scale.highSup Info.Scale.likelihood A ∧\n      Info.Scale.Ctx A = Info.Scale.lowSup (Info.Scale.rankRatio τ) A ∧\n        Info.Scale.Csim A = Info.Scale.highSup (Info.Scale.rankRatio τ) A",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.lowSup",
        "module": "Information.ScaleSpectrum",
        "type": "Info.Scale.lowSup : Info.Scale.Stat → Info.Scale.SeriesChan → EReal",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      },
      {
        "name": "Info.Scale.highSup",
        "module": "Information.ScaleSpectrum",
        "type": "Info.Scale.highSup : Info.Scale.Stat → Info.Scale.SeriesChan → EReal",
        "axioms": [
          "propext",
          "Quot.sound",
          "Classical.choice"
        ]
      }
    ]
  }
];
