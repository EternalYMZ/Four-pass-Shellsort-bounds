四遍任意长度的端点修补与可精确闭合的分区网络
研究续记，2026-11-17。原论文未修改。

本轮主要推进

1. 直接处理原始 h 链长度为 m 或 m+1 的实际随机输入，补出此前四遍
   25/18 构造的混合块误差估计，不借助未证明的平均成本长度单调性。
2. 在本构造的 m+1<g 区间，给出初等两遍位移证明，删除旧 saturation
   定理的额外依赖。
3. 找到非加性、多阶段、真实分区排序可实现的一类精确状态闭合，并能
   精确计算各局部插入排序的平均成本。
4. 证明单纯使用产品测度下的平均二阶交互能量，不能普遍控制同步到独立
   的均值迁移；要继续利用局部结构或其他额外信息。

以下都是研究推导与内部交叉复核，不等于外部同行评议或公开优先权认证。
四遍结论只针对所构造的增量族，不是全部四遍增量的最优性结论。

一、四遍构造及完整证明链的组织

对充分大的 n，取
  u=floor(n^(1/36)), alpha=(sqrt(5)-1)/2,
  k=u^8, c=nearest_integer(alpha k),
  L=min{l>=u^7:gcd(c,kl+1)=1},
  g=kL+1, Q0=u^7, h=Q0*g+c.
执行普通插入式 Shellsort，增量为 (h,g,k,1)。
已有包含排除的算术论证给出
  L=u^7+O(u^(1/4)), g~u^15, h~u^22,
  m=floor(n/h)~u^14, n~u^36,
以及 gcd(h,g)=1、g=1 mod k、m+1<g。

此前平衡长度证明的目标是前三遍后的阈值误差面积 O(u^14)。新的混合块
修补给出相同面积阶，因此可将候选四遍定理扩展为
  E T(n;h,g,k,1)=Theta(n^(25/18))
对所有充分大的 n 成立。这里 T 可取总插入移位数或关键字比较次数。

必须保留的基础输入是完整块的协方差谱估计。设 sigma=sqrt(m t(1-t))>=1，
完整块组成的平稳相位场为 Z_v，核心含 Q=Theta(u^7) 个独立完整块。
对主值频率 theta，所用三个估计为
  ||Cov(exp(i theta Z))|| <= C(1+1/(Q theta^2)),
  rho_l <= C Q theta^2/sin^2(pi l/g), l!=0, |theta|<=pi/3,
  |E exp(i theta Z_v)| <= exp(-c0 Q theta^2 sigma).
完整块可以分别具有 Bin(m,t) 或 Bin(m+1,t) 源分布，但同一块内等长。
旧来源为 work/shell_four_pass_research.txt 第2--4节。本轮已经分别完成独立
审计与省略步骤展开：
  work/audit_complete_block_curvature_2026-11-17.txt
  work/audit_complete_block_peak_2026-11-17.txt
曲率证明通过复对数锥约束、Green 核与周期接缝处的导数跳跃给出
  sum_d |Delta^2 exp(L_d)|<=28Q theta^2。
谱峰与均值证明在 m+1<g、sigma>=1、g>=32sigma 下成立；本构造对所有
阈值 sigma>=1 统一满足这些条件。sigma<1 单独用确定性端点界覆盖。
因此，此处列的是已经展开核查的引理输入，不是留待假设的额外猜想。

平衡相位分析的具体用法：置 A=Q/k^2~u^(-9)，R=floor(u^4/10)。坏逼近
性质及四舍五入误差给低频间距；dyadic 求和给
  sum_{r<=R} min{1/(A r^4),A/||rc/k||^2}=O(A^(1/3))
（截断和其余项按旧证明处理），从而中心化谱能量 O(u^28)，面积 O(u^14)。
参考场均值面积为 O(u^(27/2))，高频 O(u^11)，阈值端点 O(u^9)。
详见 outputs/shellsort_critical_spectrum_research_2026-11-17.txt 第3--5、7节。

二、任意 n 的关键：多出一个键只改变一个端点

原始 h 链中，长链恰为物理源标签的一个前缀。因此在 Q0 个完整 g 块中
至多一个混合；其余完整块仍平稳。若混合只在最后 c 条尾链，尾部端点
强度至多 2，原先 O(c theta^2) 的载波梯度估计仍成立，直接沿用原证明。

存在混合完整块时，写其计数为
  Y_s+xi_s，Y_s iid Bin(m,t)，xi_s iid Bernoulli(t)，s in E；
其余源为 Y_s。E 是长链锚点集合。新的证明实际允许任意子集 E。
因为 m+1<g，xi_s=1 仅在相位 a_s+Y_s 增加一个小键。令
  D_v=sum_{s in E} xi_s 1[a_s+Y_s=v mod g].
完整锚点集合使每个相位的端点总强度至多 1，故
  sum_v E D_v^2<=2g.

用 xi=0 定义参考场。参考场不是均匀 n 排列的输出，但仍由 Q0 个完整
平稳块和 c 尾链组成；旧相位计算只需要这些分布，因而合法适用。
最终 coarea 恒等式仅用于实际 iid-n 输入，未将参考场冒充均匀排列。

设 S_actual=S_reference+Delta S。把其余 Q0-1 个完整块独立抽为核心：
  Delta S=sum_v exp(i theta Z_v)b_v,
  b_v=w_v exp(i theta Z_full(v))(exp(i theta D_v)-1),
  delta W=sum_v b_v.
w 是独立的 c 尾链载波。由核心谱峰和上面的端点二阶矩，
  E|Delta S-mu_core delta W|^2<=C g(theta^2+1/Q).
所有频率加上 sawtooth 权重后，新增中心化能量为
  O(g(k+k^2/Q))=O(u^24)，面积为 O(u^12)。

非零均值不能丢弃。条件于所有 Y，新增 Bernoulli 按端点所在相位分组后
彼此独立。线性化给
  E|delta W|<=C sqrt(g)|theta|+|theta|E|T|+C g theta^2,
  T=sum_{s in E} w_(a_s+Y_s) exp(i theta Z_full(a_s+Y_s)).
重抽一个 Y_s，只改变自身端点及一条长度 |Y_s-Y_s'| 的弧上的相位因子。
其他端点的平均强度至多1，Efron--Stein 因而给
  Var_Y(T|w)<=C g(1+theta^2 sigma^2).

其条件均值也有精确表达式。令 p_a=P(Y=a)、f_a=1+(exp(i theta)-1)P(Y>a)，
  E_Y(T|w)=mu_full sum_v w_v A_v,
  A_v=sum_{s in E}p_(v-a_s)/f_(v-a_s).
自身在其端点不贡献覆盖，所以分母 f 的去因子是必要且正确的。
当 |theta|<=pi/3，|f_a|有绝对正下界；二项概率质量函数的总变差给
  ||A||_infinity<=C, sum_v|A_(v+1)-A_v|^2<=Cg/sigma^2.
结合尾载波的偏移梯度，置 delta=|1-exp(i theta c)|，得到
  E|T|<=C sqrt(g)(1+|theta|sigma)
          +C sqrt(g)/delta (sqrt(c)|theta|+sqrt(g)/sigma).

将此式乘核心均值衰减、除 sawtooth 分母并积分，关键新增积分为
  integral_{sigma>=1} |mu_core|/sigma dt
    <=C/sqrt(m) min{1,(tau r^2)^(-1)}, tau=Q sqrt(m)/k^2~u^(-2).
全部新增低频均值面积 O(u^10 log u)，高频均值面积 O(u^11)。
它们与新增中心化面积 O(u^12) 都低于参考场主阶 O(u^14)。

因此此次补上的长度误差不改变四遍指数。完整逐式证明及有限索引核验：
  work/shell_mixed_endpoint_continuation_2026-11-17.txt
独立复核：
  work/audit_mixed_endpoint_independent_2026-11-17.txt
共有100388次有限替换不等式核验零失败；数学结论依赖上述推导，不依赖模拟。

三、在本参数区间，两遍界可以初等证明

设 n=mh+l，0<=l<h，gcd(h,g)=1，m>=1，m+1<g<h。
固定阈值后，h 链计数 Y_s 独立且长度为 m 或 m+1。记
  z_js(y)=C_js(y)-y/g，N_j-R/g=sum_s z_js(Y_s).
因 y<g，各 C 都是一个阈值指示函数。对一个完整锚点块及同一 Y，
  sum_a Var(1[Y>a]-Y/g)
    <=2sum_a P(Y>a)(1-P(Y>a))+2 Var(Y)/g
    <=sqrt(2) sigma+2sigma^2/g<=C sigma.
长、短两个连续源类可以划为至多 h/g+2 个完整或部分块。

均值另用完整前缀身份。对共同 B~Bin(m,t)，令
  T_j(r)=#{0<=i<r:i=j mod g}-r/g，|T_j(r)|<=1。
共同变量只用于线性期望，得到
  E(N_j-R/g)=(1-t)E T_j(hB)+t E T_j(hB+l)，
所以其绝对值至多1。结合真实独立源变量的方差及布局误差，
  EH(t)<=2g+C sqrt(hg)m^(1/4)[t(1-t)]^(1/4).
积分即得
  E F(S_g S_h A)<=C n[g+sqrt(g)(nh)^(1/4)].
这替代了本构造对旧 saturation 定理的引用，且明确覆盖混合链长。

于是四遍成本分别为
  第一遍：Theta(n^2/h)=Theta(u^50)；
  第二遍：O(n sqrt(nh)/g+n h/g)=O(u^50)；
  第三遍：O(n[g+sqrt(g)(nh)^(1/4)]/k)=O(u^50)；
  末遍：O(E F_after_h,g,k)=O(nu^14)=O(u^50)。
首遍给匹配下界，比较数与移位数至多相差每遍 O(n)。
