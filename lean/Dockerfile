# Linux image for checking the Lean project: `lake build`, `lake check` and `lake comparator`
# (built into the pinned toolchain; they sandbox the project with bubblewrap).
FROM ubuntu:24.04
ARG TOOLCHAIN=leanprover/lean4:v4.36.0-rc2
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      git curl python3 ca-certificates bubblewrap rsync zstd xz-utils \
    && rm -rf /var/lib/apt/lists/*
RUN useradd -m -s /bin/bash checker \
    && mkdir -p /run/user/$(id -u checker) && chown checker:checker /run/user/$(id -u checker)
USER checker
WORKDIR /home/checker
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh \
    && sh elan-init.sh -y --default-toolchain none && rm elan-init.sh
ENV PATH=/home/checker/.elan/bin:$PATH
RUN elan toolchain install "$TOOLCHAIN" && elan default "$TOOLCHAIN" && lean --version
